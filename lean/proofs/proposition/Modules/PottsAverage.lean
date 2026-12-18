import PottsIntegrable
import PottsScalar

open MeasureTheory Filter

namespace Potts

/-- A density of mass one cannot be concentrated at the exceptional point. -/
theorem weighted_pos (f g : ℝ → ℝ) (a : ℝ)
    (hm : (∫ w, f w) = 1) (hn : ∀ w, 0 ≤ f w) (hs : ∀ w, w ≤ 0 → f w = 0)
    (hp : ∀ w, 0 < w → w ≠ a → 0 < g w)
    (hi : Integrable (fun w => g w * f w)) :
    0 < ∫ w, g w * f w := by
  have hne : ∀ᵐ w : ℝ, w ≠ a := by
    rw [ae_iff]
    simp
  have hz : 0 ≤ᵐ[volume] (fun w => g w * f w) := by
    filter_upwards [hne] with w hw
    change 0 ≤ g w * f w
    rcases le_or_gt w 0 with h | h
    · simp [hs w h]
    exact mul_nonneg (hp w h hw).le (hn w)
  apply lt_of_le_of_ne (integral_nonneg_of_ae hz)
  intro he
  have heq := (integral_eq_zero_iff_of_nonneg_ae hz hi).mp he.symm
  have hf : f =ᵐ[volume] 0 := by
    filter_upwards [hne, heq] with w hw he'
    change f w = 0
    rcases le_or_gt w 0 with h | h
    · exact hs w h
    exact (mul_eq_zero.mp (show g w * f w = 0 from he')).resolve_left (hp w h hw).ne'
  have h := integral_congr_ae hf
  rw [hm] at h
  simp at h

/-- The only point where the tangent can meet the integrand is z/t. -/
theorem strict_average (q t : ℝ) (f : ℝ → ℝ) (hq : 2 < q) (ht : 0 < t)
    (hf : Integrable f) (hn : ∀ w, 0 ≤ f w) (hs : ∀ w, w ≤ 0 → f w = 0)
    (hm : (∫ w, f w) = 1)
    (h4 : Integrable (fun w : ℝ => w ^ (4 : ℕ) * f w)) :
    let m := ∫ w, w * f w
    let l := ∫ w, Real.log ((Real.exp (t*w)+q-1)/q) * f w
    let j := ∫ w, w * ((Real.exp (t*w)-1)/(Real.exp (t*w)+q-1)) * f w
    0 < m ∧ ∃ c : ℝ, 0 < c ∧
      c * (t*m - 2 * Real.log (q-1)) < l - (q-1)/(2*q)*t*j - t/q*m := by
  intro m l j
  obtain ⟨hM,hL,hJ⟩ := integrable_parts q t f hq ht hf hn hs h4
  obtain ⟨c,hc,hg⟩ := support q hq
  refine ⟨weighted_pos f (fun w => w) 0 hm hn hs (fun _ h _ => h) hM,
    c, hc, ?_⟩
  let z := 2 * Real.log (q-1)
  let g := fun w : ℝ => G q (t*w) - c*(t*w-z)
  have hp : ∀ w : ℝ, 0 < w → w ≠ z/t → 0 < g w := by
    intro w hw hne
    apply sub_pos.mpr
    apply hg _ (mul_nonneg ht.le hw.le)
    intro he
    exact hne ((eq_div_iff ht.ne').mpr ((mul_comm w t).trans he))
  let W := fun w : ℝ => w * f w
  let L := fun w : ℝ => Real.log ((Real.exp (t*w)+q-1)/q) * f w
  let J := fun w : ℝ => w * ((Real.exp (t*w)-1)/(Real.exp (t*w)+q-1)) * f w
  let k := (q-1)/(2*q)*t
  have eq : (fun w => g w * f w) =
      (fun w => L w - k * J w - t/q * W w - c * (t * W w - z * f w)) := by
    funext w
    unfold g G L k J W
    ring
  have h₁ : Integrable (fun w => L w - k * J w) :=
    hL.sub (hJ.const_mul k)
  have h₂ : Integrable (fun w => L w - k * J w - t/q * W w) :=
    h₁.sub (hM.const_mul (t/q))
  have h₃ : Integrable (fun w => t * W w - z * f w) :=
    (hM.const_mul t).sub (hf.const_mul z)
  have hi : Integrable (fun w => g w * f w) := by
    rw [eq]
    exact h₂.sub (h₃.const_mul c)
  have h := weighted_pos f g (z/t) hm hn hs hp hi
  have hw : Integrable W := hM
  have hj : Integrable J := hJ
  have hl : Integrable L := hL
  rw [eq, integral_sub h₂ (h₃.const_mul c), integral_sub h₁ (hw.const_mul (t/q)),
    integral_sub hl (hj.const_mul k), integral_const_mul, integral_const_mul,
    integral_const_mul, integral_sub (hw.const_mul t) (hf.const_mul z),
    integral_const_mul, integral_const_mul, hm, mul_one] at h
  exact sub_pos.mp h

end Potts
