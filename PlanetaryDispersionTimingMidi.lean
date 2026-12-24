import Std

/-!
# Planetary Dispersion 1.2.0 — propagation timing and MIDI controls

Exact arithmetic model of the standalone timing node and default MIDI mappings.
Times are rational seconds after sanitising non-finite inputs. These statements
do not model floating-point rounding, a downstream delay line, or a device.
-/

namespace PDTime

-- PlanetaryTimingNode.cpp, Execute. MaxDelaySeconds in PlanetaryMonitorData.h.
-- Existing mode passes through unchanged at this stage and is deliberately
-- excluded from the following bounds. No Delay selects zero.
def bounded (s : Rat) : Rat := if s < 0 then 0 else if 30 < s then 30 else s

def spread (first t : Rat) := bounded (t - first)

def travel (distance speed : Rat) :=
  bounded (if 0 < speed then (if distance < 0 then 0 else distance) / speed else -1)

theorem delay_range (s : Rat) : 0 ≤ bounded s ∧ bounded s ≤ 30 := by
  unfold bounded
  grind

theorem earliest_zero (first : Rat) : spread first first = 0 := by
  unfold spread bounded
  grind

theorem common_shift (first t offset : Rat) :
    spread (first + offset) (t + offset) = spread first t := by
  unfold spread
  congr 1
  grind

-- For any two ordered bands, clipping cannot reverse or enlarge the gap.
theorem gap_bounds (first a b : Rat) (hab : a ≤ b) :
    0 ≤ spread first b - spread first a ∧ spread first b - spread first a ≤ b - a := by
  unfold spread bounded
  grind

theorem gap_exact (first a b : Rat) (ha : first ≤ a) (hab : a ≤ b)
    (hb : b - first ≤ 30) : spread first b - spread first a = b - a := by
  unfold spread bounded
  grind

theorem invalid_speed (d v : Rat) (hv : v ≤ 0) : travel d v = 0 := by
  unfold travel bounded
  grind

theorem negative_distance (d v : Rat) (hd : d < 0) : travel d v = 0 := by
  unfold travel bounded
  simp [hd]
  grind

-- bLimited tests strict overflow, so equality is allowed.
theorem travel_limit (d v : Rat) (hv : 0 < v) : 30 < d / v ↔ 30 * v < d :=
  Rat.lt_div_iff hv

theorem travel_exact (d v : Rat) (hd : 0 ≤ d) (hv : 0 < v) (h : d ≤ 30 * v) :
    travel d v = d / v := by
  have lower := Rat.div_lt_iff (a := d) (c := 0) hv
  have upper := travel_limit d v hv
  unfold travel bounded
  grind

theorem travel_clipped (d v : Rat) (hv : 0 < v) (h : 30 * v < d) :
    travel d v = 30 := by
  have hs := (travel_limit d v hv).mpr h
  unfold travel bounded
  grind

end PDTime

namespace PDMidi

-- PlanetaryBandControlsSweep.cpp, OnDistanceMidi. Default routes only,
-- after clamping and when the distance override does not intercept the CC.
abbrev CC := Fin 128

def bands (v : CC) : Nat := if v.val < 43 then 9 else if v.val < 85 then 16 else 32

theorem band_ranges (v : CC) :
    (bands v = 9 ↔ v.val ≤ 42) ∧
    (bands v = 16 ↔ 43 ≤ v.val ∧ v.val ≤ 84) ∧
    (bands v = 32 ↔ 85 ≤ v.val) := by
  unfold bands
  grind

-- CC 92 and 93 use the same nearest-integer mapping.
def percent (v : CC) : Nat := (v.val * 100 + 63) / 127

theorem percent_range (v : CC) : percent v ≤ 100 := by
  unfold percent
  omega

theorem percent_rounding (v : CC) :
    127 * percent v ≤ 100 * v.val + 63 ∧ 100 * v.val ≤ 127 * percent v + 63 := by
  unfold percent
  omega

theorem percent_step (a b : CC) (h : b.val = a.val + 1) :
    percent a ≤ percent b ∧ percent b ≤ percent a + 1 := by
  unfold percent
  omega

theorem endpoints : percent 0 = 0 ∧ percent 127 = 100 := by decide

-- CC 94. One unit is 1/336 dB, making the two slopes exactly integral.
def gain (v : CC) : Int :=
  if v.val ≤ 64 then ((v.val : Int) - 64) * 315 else ((v.val : Int) - 64) * 128

theorem slopes : (315 : Rat) / 336 = 60 / 64 ∧ (128 : Rat) / 336 = 24 / 63 := by grind

theorem gain_anchors : gain 0 = -60 * 336 ∧ gain 64 = 0 ∧ gain 127 = 24 * 336 := by decide

theorem gain_strict (a b : CC) (h : a.val < b.val) : gain a < gain b := by
  unfold gain
  grind

theorem gain_bounds (v : CC) :
    -60 * 336 ≤ gain v ∧ gain v ≤ 24 * 336 ∧ (gain v = 0 ↔ v.val = 64) := by
  unfold gain
  split <;> omega

-- Each held-button key uses a channel and a 7-bit controller number.
def buttonKey (channel : Nat) (cc : CC) := channel * 128 + cc.val

theorem independent_keys (a b : Nat) (x y : CC) :
    buttonKey a x = buttonKey b y ↔ a = b ∧ x = y := by
  unfold buttonKey
  have hx := x.isLt
  have hy := y.isLt
  rw [Fin.ext_iff]
  grind

-- For an enabled default toggle route, a press fires only on a rising edge.
-- The pair records (held after this message, fired on this message).
def button (held : Bool) (v : CC) : Bool × Bool :=
  if v.val < 64 then (false, false)
  else if held then (true, false) else (true, true)

theorem held_does_not_repeat (held : Bool) (v w : CC) (hv : 64 ≤ v.val) :
    (button (button held v).1 w).2 = false := by
  unfold button
  grind

theorem release_rearms (held : Bool) (v w : CC) (hv : v.val < 64) (hw : 64 ≤ w.val) :
    button held v = (false, false) ∧ button (button held v).1 w = (true, true) := by
  unfold button
  grind

end PDMidi

#print axioms PDTime.gap_bounds
#print axioms PDTime.travel_exact
#print axioms PDMidi.percent_rounding
#print axioms PDMidi.gain_bounds
