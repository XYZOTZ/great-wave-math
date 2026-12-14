module

public import SquareSearch

/-! 固定的有限范围由 Lean 内核计算。以下各行可以彼此独立地核对。 -/

@[expose] public section

namespace GreatWave.Square

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

theorem checked_2_1014 : verify 3 2 1014 = true := by decide +kernel
theorem checked_2_1015 : verify 3 2 1015 = true := by decide +kernel
theorem checked_2_1016 : verify 3 2 1016 = true := by decide +kernel
theorem checked_2_1017 : verify 3 2 1017 = true := by decide +kernel
theorem checked_2_1018 : verify 3 2 1018 = true := by decide +kernel
theorem checked_2_1019 : verify 3 2 1019 = true := by decide +kernel
theorem checked_2_1020 : verify 3 2 1020 = true := by decide +kernel
theorem checked_3_640 : verify 2 3 640 = true := by decide +kernel
theorem checked_3_641 : verify 2 3 641 = true := by decide +kernel
theorem checked_3_642 : verify 2 3 642 = true := by decide +kernel
theorem checked_3_643 : verify 2 3 643 = true := by decide +kernel
theorem checked_3_644 : verify 2 3 644 = true := by decide +kernel

theorem checked_two (i : ℕ) (hl : 1014 ≤ i) (hu : i ≤ 1020) : verify 3 2 i = true := by
  have he : i = 1014 ∨ i = 1015 ∨ i = 1016 ∨ i = 1017 ∨ i = 1018 ∨ i = 1019 ∨ i = 1020 := by omega
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact checked_2_1014
  · exact checked_2_1015
  · exact checked_2_1016
  · exact checked_2_1017
  · exact checked_2_1018
  · exact checked_2_1019
  · exact checked_2_1020

theorem checked_three (i : ℕ) (hl : 640 ≤ i) (hu : i ≤ 644) : verify 2 3 i = true := by
  have he : i = 640 ∨ i = 641 ∨ i = 642 ∨ i = 643 ∨ i = 644 := by omega
  rcases he with rfl|rfl|rfl|rfl|rfl
  · exact checked_3_640
  · exact checked_3_641
  · exact checked_3_642
  · exact checked_3_643
  · exact checked_3_644

end GreatWave.Square
