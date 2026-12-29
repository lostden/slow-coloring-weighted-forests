module
public import Grove.Binary
public import Grove.Repair
public import Mathlib.Analysis.Real.Sqrt

/-! The smaller root selects the numerical bound and the affine characterization. -/
@[expose] public section
namespace Grove
open Finset

theorem golden_ratio : Ratio ((3-Real.sqrt 5)/2) := by
  have e := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have p := Real.sqrt_nonneg 5
  have a : 2 < Real.sqrt 5 := by nlinarith
  have b : Real.sqrt 5 < 3 := by nlinarith
  constructor
  · linarith
  · linarith
  · linarith

theorem main_bound : Universal (3-Real.sqrt 5) ((3-Real.sqrt 5)/2) := by
  intro V _ p w S f h
  linarith only [corrected _ golden_ratio f h]

theorem sharp_coefficient {a : ℝ} :
    Universal (2*a) a ↔ (3-Real.sqrt 5)/2 ≤ a := by
  refine ⟨sharp golden_ratio,fun h => ?_⟩
  intro V _ p w S f g
  have r := mass_mono g (root_sub p S) (Subset.refl S)
  have t : 0 ≤ 2*mass w S - mass w (roots p S) := by
    linarith [mass_nn g (Subset.refl S)]
  linarith only [corrected _ golden_ratio f g,mul_le_mul_of_nonneg_right h t]

end Grove
