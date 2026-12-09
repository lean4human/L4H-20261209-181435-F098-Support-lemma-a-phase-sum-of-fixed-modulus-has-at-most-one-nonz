import Mathlib

/-- Lemma 2 (support obstruction): if `|∑_p a_p u_p|` takes one fixed value `c` for all
independent phases `u_p ∈ 𝕋`, then at most one `a_p` is nonzero. -/
def wishpool_target_prop : Prop :=
  ∀ (m : ℕ) (a : Fin m → ℂ) (c : ℝ),
    (∀ u : Fin m → ℂ, (∀ p, ‖u p‖ = 1) → ‖∑ p, a p * u p‖ = c) →
      ∀ p q : Fin m, a p ≠ 0 → a q ≠ 0 → p = q
