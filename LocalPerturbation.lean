import Mathlib

open scoped BigOperators

namespace BellSettings

/-- A normalized finite signed update stays a probability vector when each
entry of the update is dominated by the original entry. -/
theorem probability_update {ι : Type*} [Fintype ι]
    (w d : ι → ℝ) (ε : ℝ) (he : 0 ≤ ε)
    (hw : ∑ i, w i = 1) (hd : ∑ i, d i = 0)
    (hbound : ∀ i, ε * |d i| ≤ w i) :
    (∀ i, 0 ≤ w i + ε * d i) ∧ (∑ i, (w i + ε * d i)) = 1 := by
  constructor
  · intro i
    have h := mul_le_mul_of_nonneg_left (neg_abs_le (d i)) he
    rw [mul_neg] at h
    linarith [hbound i]
  · simp [Finset.sum_add_distrib, ← Finset.mul_sum, hw, hd]

/-- The explicit signed update realizes the target mixture in every coordinate. -/
theorem coordinate_update {ι : Type*} [Fintype ι]
    (w d v : ι → ℝ) (p q ε : ℝ)
    (hp : ∑ i, w i * v i = p)
    (hd : ∑ i, d i * v i = q - p) :
    (∑ i, (w i + ε * d i) * v i) = (1 - ε) * p + ε * q := by
  simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, hp, hd]
  ring

#print axioms probability_update
#print axioms coordinate_update

/-- If a direction erased by deletion has a nonzero facet coefficient, every
surviving coordinate vector has a lift in the facet's affine hyperplane. -/
theorem lift_to_hyperplane {E V : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup V] [Module ℝ V] (facet : E →ₗ[ℝ] ℝ)
    (project : E →ₗ[ℝ] V) (offset : ℝ) (base erased : E)
    (herased : project erased = 0) (hfacet : facet erased ≠ 0) :
    ∃ lifted : E, project lifted = project base ∧ facet lifted = offset := by
  refine ⟨base + ((offset - facet base) / facet erased) • erased, ?_, ?_⟩
  · simp [herased]
  · simp only [map_add, map_smul, smul_eq_mul]
    rw [div_mul_cancel₀ _ hfacet]
    ring

#print axioms lift_to_hyperplane

end BellSettings
