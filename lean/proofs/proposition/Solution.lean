import Target

/-! Proof of the support lemma. If two coefficients a_p, a_q (p ≠ q) were nonzero, put
phases s, t ∈ {±1, ±i} at p and q and 1 elsewhere. The fixed modulus gives eight equal
squared norms; two alternating combinations give Re(a_p conj a_q) = Im(a_p conj a_q) = 0,
so |a_p|^2 |a_q|^2 = 0. -/

theorem wishpool_solution : wishpool_target_prop := by
  intro m a c h p q hp hq
  by_contra hpq
  let u : ℂ → ℂ → Fin m → ℂ := fun s t r => if r = p then s else if r = q then t else 1
  have hu : ∀ s t : ℂ, ‖s‖ = 1 → ‖t‖ = 1 → ∀ r, ‖u s t r‖ = 1 := by
    intro s t hs ht r
    simp only [u]
    split_ifs
    · exact hs
    · exact ht
    · exact norm_one
  have hsum : ∀ s t : ℂ, ∑ r, a r * u s t r = (∑ r, a r) + a p * (s - 1) + a q * (t - 1) := by
    intro s t
    have hr : ∀ r, a r * u s t r = a r + (if r = p then a p * (s - 1) else 0) +
        (if r = q then a q * (t - 1) else 0) := by
      intro r
      simp only [u]
      by_cases hrp : r = p
      · have hrq : ¬ r = q := fun hrq => hpq (hrp.symm.trans hrq)
        simp only [ite_eq_left hrp, ite_eq_right hrq]
        rw [hrp]
        ring
      · by_cases hrq : r = q
        · simp only [ite_eq_right hrp, ite_eq_left hrq]
          rw [hrq]
          ring
        · simp only [ite_eq_right hrp, ite_eq_right hrq]
          ring
    rw [Finset.sum_congr rfl (fun r _ => hr r), Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp [Finset.sum_ite_eq']
  have key : ∀ s t : ℂ, ‖s‖ = 1 → ‖t‖ = 1 →
      ((∑ r, a r) + a p * (s - 1) + a q * (t - 1)).re ^ 2 +
        ((∑ r, a r) + a p * (s - 1) + a q * (t - 1)).im ^ 2 = c ^ 2 := by
    intro s t hs ht
    have h1 := h (u s t) (hu s t hs ht)
    rw [hsum s t] at h1
    rw [← h1, Complex.sq_norm, Complex.normSq_apply]
    ring
  have n1 : ‖(1 : ℂ)‖ = 1 := norm_one
  have nm1 : ‖(-1 : ℂ)‖ = 1 := by rw [norm_neg, norm_one]
  have nI : ‖Complex.I‖ = 1 := Complex.norm_I
  have nmI : ‖-Complex.I‖ = 1 := by rw [norm_neg, Complex.norm_I]
  have e1 := key 1 1 n1 n1
  have e2 := key (-1) 1 nm1 n1
  have e3 := key 1 (-1) n1 nm1
  have e4 := key (-1) (-1) nm1 nm1
  have e5 := key Complex.I 1 nI n1
  have e6 := key (-Complex.I) 1 nmI n1
  have e7 := key Complex.I (-1) nI nm1
  have e8 := key (-Complex.I) (-1) nmI nm1
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.sub_re,
    Complex.sub_im, Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im,
    Complex.I_re, Complex.I_im] at e1 e2 e3 e4 e5 e6 e7 e8
  have k1 : (a p).re * (a q).re + (a p).im * (a q).im = 0 := by
    linear_combination (e1 - e2 - e3 + e4) / 8
  have k2 : (a p).re * (a q).im - (a p).im * (a q).re = 0 := by
    linear_combination (e5 - e6 - e7 + e8) / 8
  have hA := Complex.normSq_pos.mpr hp
  have hB := Complex.normSq_pos.mpr hq
  rw [Complex.normSq_apply] at hA hB
  have hprod : ((a p).re * (a p).re + (a p).im * (a p).im) *
      ((a q).re * (a q).re + (a q).im * (a q).im) = 0 := by
    linear_combination ((a p).re * (a q).re + (a p).im * (a q).im) * k1 +
      ((a p).re * (a q).im - (a p).im * (a q).re) * k2
  have := mul_pos hA hB
  linarith
