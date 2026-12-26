import Mathlib

noncomputable section

namespace QBI

/- R01: independent rank approach. FHT N71 transfer, followed by
   algebraic response obstruction. No physical realization assumed proved. -/

/-- Banach fixed point with explicit a-priori estimate. -/
theorem contraction_fixed_point {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    (Φ : X → X) {q : ℝ} (hq0 : 0 ≤ q) (hq : q < 1)
    (hΦ : ∀ x y, dist (Φ x) (Φ y) ≤ q * dist x y) :
    ∃ x, Φ x = x ∧ (∀ y, Φ y = y → y = x) ∧ ∀ x₀, dist x₀ x ≤ dist x₀ (Φ x₀) / (1 - q) := by
  have hq1 : (⟨q, hq0⟩ : NNReal) < 1 := NNReal.coe_lt_one.1 hq
  have hc : ContractingWith (⟨q, hq0⟩ : NNReal) Φ :=
    ⟨hq1, LipschitzWith.of_dist_le_mul fun x y => hΦ x y⟩
  exact ⟨ContractingWith.fixedPoint Φ hc, ContractingWith.fixedPoint_isFixedPt hc,
    fun y hy => ContractingWith.fixedPoint_unique hc hy,
    fun x₀ => ContractingWith.dist_fixedPoint_le hc x₀⟩

/-- Perturbative semiclassical back-reaction: unique self-consistent solution near the
    base solution `a₀` when `ε ‖K‖ ℓ < 1`. -/
theorem perturbative_backreaction {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] (a₀ : X) (Kop : Y →L[ℝ] X)
    (S : X → Y) {ε ℓ : ℝ} (hε : 0 ≤ ε) (hℓ : 0 ≤ ℓ) (hS : ∀ x y, ‖S x - S y‖ ≤ ℓ * ‖x - y‖)
    (hsmall : ε * ‖Kop‖ * ℓ < 1) :
    ∃ a, a = a₀ + ε • Kop (S a) ∧ (∀ b, b = a₀ + ε • Kop (S b) → b = a) ∧
      ‖a - a₀‖ ≤ ε * ‖Kop‖ * ‖S a₀‖ / (1 - ε * ‖Kop‖ * ℓ) := by
  have : Nonempty X := ⟨a₀⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : X → X, ∀ b, Φ b = a₀ + ε • Kop (S b) := ⟨_, fun _ => rfl⟩
  have hq0 : 0 ≤ ε * ‖Kop‖ * ℓ := mul_nonneg (mul_nonneg hε (norm_nonneg _)) hℓ
  have hlip : ∀ x y, dist (Φ x) (Φ y) ≤ (ε * ‖Kop‖ * ℓ) * dist x y := by
    intro x y
    have e : Φ x - Φ y = ε • Kop (S x - S y) := by
      rw [hΦ, hΦ, map_sub, smul_sub]
      abel
    rw [dist_eq_norm, e, norm_smul, Real.norm_of_nonneg hε, dist_eq_norm]
    have h1 := Kop.le_opNorm (S x - S y)
    have h2 := mul_le_mul_of_nonneg_left (hS x y) (norm_nonneg Kop)
    calc ε * ‖Kop (S x - S y)‖ ≤ ε * (‖Kop‖ * ‖S x - S y‖) := mul_le_mul_of_nonneg_left h1 hε
      _ ≤ ε * (‖Kop‖ * (ℓ * ‖x - y‖)) := mul_le_mul_of_nonneg_left h2 hε
      _ = ε * ‖Kop‖ * ℓ * ‖x - y‖ := by ring
  obtain ⟨a, ha, huniq, hest⟩ := contraction_fixed_point Φ hq0 hsmall hlip
  have hpos : 0 < 1 - ε * ‖Kop‖ * ℓ := by linarith
  refine ⟨a, ?_, fun b hb => huniq b ?_, ?_⟩
  · rw [← hΦ]
    exact ha.symm
  · rw [hΦ]
    exact hb.symm
  · have h0 : dist a₀ (Φ a₀) ≤ ε * ‖Kop‖ * ‖S a₀‖ := by
      rw [dist_eq_norm, hΦ, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hε]
      have h1 := Kop.le_opNorm (S a₀)
      have h2 := mul_le_mul_of_nonneg_left h1 hε
      exact h2.trans_eq (by ring)
    have h3 := (le_div_iff₀ hpos).1 (hest a₀)
    rw [le_div_iff₀ hpos, norm_sub_rev, ← dist_eq_norm]
    linarith

/-- A left inverse preserves distinguishability of source variations. -/
theorem response_injective {X Y : Type*} (R : X → Y) (L : Y → X)
    (h : ∀ x, L (R x) = x) : Function.Injective R := by
  intro x y hxy
  exact (h x).symm.trans ((congrArg L hxy).trans (h y))

/-- A triangular response with nonzero diagonal has trivial kernel.
    The order is abstract; no physical causal realization is asserted. -/
theorem triangular_kernel {n : ℕ} (A : ℕ → ℕ → ℝ) (x : ℕ → ℝ)
    (hd : ∀ i, i < n → A i i ≠ 0)
    (he : ∀ i, i < n → ∑ j ∈ Finset.range (i + 1), A i j * x j = 0) :
    ∀ i, i < n → x i = 0 := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    have hs : ∑ j ∈ Finset.range i, A i j * x j = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hj' := Finset.mem_range.mp hj
      rw [ih j hj' (lt_trans hj' hi), mul_zero]
    have hh := he i hi
    rw [Finset.sum_range_succ, hs, zero_add] at hh
    exact (mul_eq_zero.mp hh).resolve_left (hd i hi)

/-- An injective response through a finite-dimensional intermediate space
    bounds the dimension of every finite-dimensional source family. -/
theorem factor_rank_bound {U V W : Type*}
    [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup W] [Module ℝ W]
    (E : U →ₗ[ℝ] V) (D : V →ₗ[ℝ] W)
    (h : Function.Injective (D.comp E)) :
    Module.finrank ℝ U ≤ Module.finrank ℝ V := by
  apply LinearMap.finrank_le_finrank_of_injective (f := E)
  intro x y hxy
  apply h
  exact congrArg D hxy

/-- Arbitrarily large injective response families exclude a common
    finite-dimensional linear factorization. -/
theorem no_finite_factor {X V Y : Type*}
    [AddCommGroup X] [Module ℝ X]
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup Y] [Module ℝ Y]
    (R : X →ₗ[ℝ] Y) (E : X →ₗ[ℝ] V) (D : V →ₗ[ℝ] Y)
    (hf : R = D.comp E)
    (hw : ∀ n : ℕ, ∃ J : (Fin n → ℝ) →ₗ[ℝ] X,
      Function.Injective (R.comp J)) : False := by
  obtain ⟨J, hJ⟩ := hw (Module.finrank ℝ V + 1)
  have hi : Function.Injective (D.comp (E.comp J)) := by
    intro x y hxy
    apply hJ
    rw [hf]
    exact hxy
  have hb := factor_rank_bound (E.comp J) D hi
  simp at hb

end QBI

#print axioms QBI.contraction_fixed_point
#print axioms QBI.perturbative_backreaction
#print axioms QBI.response_injective
#print axioms QBI.triangular_kernel
#print axioms QBI.factor_rank_bound
#print axioms QBI.no_finite_factor
