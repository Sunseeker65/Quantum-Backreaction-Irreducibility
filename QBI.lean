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

set_option maxHeartbeats 12000000
open scoped BigOperators
namespace FHTN38Geometry
def qarA22Conserved (H ρ P : ℝ→ℝ) : Prop := ∀ t,HasDerivAt ρ (-3*H t*(ρ t+P t)) t

theorem qar_a22_conserved_zero (H : ℝ→ℝ) : qarA22Conserved H (fun _=>0) (fun _=>0) := by
  intro t; simpa using (hasDerivAt_const t (0:ℝ))

theorem qar_a22_conserved_cosmological (H : ℝ→ℝ) (c : ℝ) : qarA22Conserved H (fun _=>c) (fun _=>-c) := by
  intro t; simpa using (hasDerivAt_const t c)

theorem qar_a22_conserved_add (H ρ P σ Q : ℝ→ℝ)
    (h1 : qarA22Conserved H ρ P) (h2 : qarA22Conserved H σ Q) :
    qarA22Conserved H (fun t=>ρ t+σ t) (fun t=>P t+Q t) := by
  intro t
  apply ((h1 t).add (h2 t)).congr_deriv
  ring

theorem qar_a22_conserved_scale (H ρ P : ℝ→ℝ) (c : ℝ) (h : qarA22Conserved H ρ P) :
    qarA22Conserved H (fun t=>c*ρ t) (fun t=>c*P t) := by
  intro t
  apply ((h t).const_mul c).congr_deriv
  ring

theorem qar_a22_conserved_sub (H ρ P σ Q : ℝ→ℝ)
    (h1 : qarA22Conserved H ρ P) (h2 : qarA22Conserved H σ Q) :
    qarA22Conserved H (fun t=>ρ t-σ t) (fun t=>P t-Q t) := by
  intro t
  apply ((h1 t).sub (h2 t)).congr_deriv
  ring


end FHTN38Geometry
#print axioms FHTN38Geometry.qar_a22_conserved_zero
#print axioms FHTN38Geometry.qar_a22_conserved_cosmological
#print axioms FHTN38Geometry.qar_a22_conserved_add
#print axioms FHTN38Geometry.qar_a22_conserved_scale
#print axioms FHTN38Geometry.qar_a22_conserved_sub

namespace FHTN43Backreaction
open FHTN38Geometry

-- Cosmic-time FLRW constraint, including spatial curvature.  No division
-- by the Hubble parameter is used, so the identity also holds at turning points.
def constraint (a H rho : ℝ → ℝ) (K Λ κ : ℝ) (t : ℝ) : ℝ :=
  3*((H t)^2+K/(a t)^2)-Λ-κ*rho t

def accelerationResidual (a H rho p : ℝ → ℝ) (K κ : ℝ) (t : ℝ) : ℝ :=
  2*(deriv H t-K/(a t)^2)+κ*(rho t+p t)

theorem constraint_derivative (a H rho p : ℝ → ℝ) (K Λ κ t : ℝ)
    (ha : a t ≠ 0) (hA : HasDerivAt a (H t*a t) t)
    (hH : HasDerivAt H (deriv H t) t)
    (hR : HasDerivAt rho (-3*H t*(rho t+p t)) t) :
    HasDerivAt (constraint a H rho K Λ κ)
      (3*H t*accelerationResidual a H rho p K κ t) t := by
  have h := (((hH.pow 2).add ((hasDerivAt_const t K).div (hA.pow 2) (pow_ne_zero 2 ha))).const_mul 3).sub (hasDerivAt_const t Λ)
  have hd := h.sub (hR.const_mul κ)
  change HasDerivAt (fun u => 3*((H u)^2+K/(a u)^2)-Λ-κ*rho u) _ t
  apply hd.congr_deriv
  unfold accelerationResidual
  simp only [Pi.pow_apply]
  field_simp [ha]
  ring

theorem constraint_propagation (a H rho p : ℝ → ℝ) (K Λ κ : ℝ)
    (ha : ∀ t, a t ≠ 0) (hA : ∀ t, HasDerivAt a (H t*a t) t)
    (hH : ∀ t, HasDerivAt H (deriv H t) t)
    (hR : qarA22Conserved H rho p)
    (he : ∀ t, accelerationResidual a H rho p K κ t = 0)
    (t₀ : ℝ) (h₀ : constraint a H rho K Λ κ t₀ = 0) :
    ∀ t, constraint a H rho K Λ κ t = 0 := by
  have hd (t : ℝ) : HasDerivAt (constraint a H rho K Λ κ) 0 t := by
    simpa [he t] using constraint_derivative a H rho p K Λ κ t (ha t) (hA t) (hH t) (hR t)
  intro t
  exact (is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt) (fun u => (hd u).deriv) t t₀).trans h₀

theorem acceleration_off_turning (a H rho p : ℝ → ℝ) (K Λ κ t : ℝ)
    (ha : a t ≠ 0) (hA : HasDerivAt a (H t*a t) t)
    (hH : HasDerivAt H (deriv H t) t)
    (hR : HasDerivAt rho (-3*H t*(rho t+p t)) t)
    (hc : ∀ u, constraint a H rho K Λ κ u = 0) (hn : H t ≠ 0) :
    accelerationResidual a H rho p K κ t = 0 := by
  have hz : constraint a H rho K Λ κ = fun _ => 0 := funext hc
  have hd := (constraint_derivative a H rho p K Λ κ t ha hA hH hR).deriv
  rw [hz] at hd
  have hm : 3*H t*accelerationResidual a H rho p K κ t = 0 := by simpa using hd.symm
  exact (mul_eq_zero.mp hm).resolve_left (mul_ne_zero (by norm_num) hn)

-- Relative Ward identity plus a conserved renormalized reference is enough
-- for propagation; the reference and relative Ward identity are explicit inputs.
theorem relative_source_constraint (a H r q dr dp : ℝ → ℝ) (K Λ κ : ℝ)
    (ha : ∀ t, a t ≠ 0) (hA : ∀ t, HasDerivAt a (H t*a t) t)
    (hH : ∀ t, HasDerivAt H (deriv H t) t)
    (href : qarA22Conserved H r q) (hrel : qarA22Conserved H dr dp)
    (he : ∀ t, accelerationResidual a H (fun u => r u+dr u) (fun u => q u+dp u) K κ t = 0)
    (t₀ : ℝ) (h₀ : constraint a H (fun u => r u+dr u) K Λ κ t₀ = 0) :
    ∀ t, constraint a H (fun u => r u+dr u) K Λ κ t = 0 :=
  constraint_propagation a H _ _ K Λ κ ha hA hH
    (qar_a22_conserved_add H r q dr dp href hrel) he t₀ h₀

end FHTN43Backreaction
#print axioms FHTN43Backreaction.constraint_derivative
#print axioms FHTN43Backreaction.constraint_propagation
#print axioms FHTN43Backreaction.acceleration_off_turning
#print axioms FHTN43Backreaction.relative_source_constraint


namespace QBI
theorem weighted_sum_lipschitz {ι : Type*} (s : Finset ι) (w sP sQ : ι → ℝ) (L : ℝ)
    (h : ∀ i ∈ s, |sP i - sQ i| ≤ L) :
    |∑ i ∈ s, w i * sP i - ∑ i ∈ s, w i * sQ i| ≤ (∑ i ∈ s, |w i|) * L := by
  rw [← Finset.sum_sub_distrib]
  calc |∑ i ∈ s, (w i * sP i - w i * sQ i)|
      ≤ ∑ i ∈ s, |w i * sP i - w i * sQ i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ s, |w i| * |sP i - sQ i| :=
        Finset.sum_congr rfl fun i _ => by rw [← mul_sub, abs_mul]
    _ ≤ ∑ i ∈ s, |w i| * L :=
        Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i hi) (abs_nonneg _)
    _ = (∑ i ∈ s, |w i|) * L := by rw [Finset.sum_mul]


/-- A full response matrix with causal zeros reduces to the certified prefix kernel. -/
theorem causal_response_kernel (n : ℕ) (A : ℕ → ℕ → ℝ) (x : ℕ → ℝ)
    (hd : ∀ i, i < n → A i i ≠ 0)
    (hz : ∀ i j, i < j → j < n → A i j = 0)
    (he : ∀ i, i < n → ∑ j ∈ Finset.range n, A i j * x j = 0) :
    ∀ i, i < n → x i = 0 := by
  apply triangular_kernel A x hd
  intro i hi
  have hs : Finset.range (i + 1) ⊆ Finset.range n := by
    intro j hj
    simp only [Finset.mem_range] at hj ⊢
    omega
  have hzero : ∑ j ∈ Finset.range n \ Finset.range (i + 1), A i j * x j = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hm := Finset.mem_sdiff.mp hj
    have hn := Finset.mem_range.mp hm.1
    have hnot : ¬ j < i + 1 := fun h => hm.2 (Finset.mem_range.mpr h)
    rw [hz i j (by omega) hn, zero_mul]
  have hh := Finset.sum_sdiff (f := fun j => A i j * x j) hs
  rw [hzero, zero_add, he i hi] at hh
  exact hh

/-- Feedback cannot erase a source direction if the bare response is injective. -/
theorem feedback_preserves_injectivity {X Y : Type*} [AddCommGroup Y]
    (B R : X → Y) (T : Y → Y) (hB : Function.Injective B)
    (h : ∀ x, R x = B x + T (R x)) : Function.Injective R := by
  intro x y he
  apply hB
  have hx := h x
  have hy := h y
  rw [he] at hx
  exact add_right_cancel (hx.symm.trans hy)

/-- A common linear feedback equation transfers arbitrary finite rank witnesses. -/
theorem feedback_no_finite_factor {X Y V : Type*}
    [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (B R : X →ₗ[ℝ] Y) (T : Y → Y) (E : X →ₗ[ℝ] V) (D : V →ₗ[ℝ] Y)
    (h : ∀ x, R x = B x + T (R x)) (hf : R = D.comp E)
    (hw : ∀ n : ℕ, ∃ J : (Fin n → ℝ) →ₗ[ℝ] X,
      Function.Injective (B.comp J)) : False := by
  apply no_finite_factor R E D hf
  intro n
  obtain ⟨J, hJ⟩ := hw n
  refine ⟨J, ?_⟩
  exact feedback_preserves_injectivity (B.comp J) (R.comp J) T hJ (fun x => h (J x))

/-- The FLRW constraint recovers density from identical geometry when coupling is nonzero. -/
theorem geometry_recovers_density (a H r s : ℝ → ℝ) (K Λ κ : ℝ) (hκ : κ ≠ 0)
    (hr : ∀ t, FHTN43Backreaction.constraint a H r K Λ κ t = 0)
    (hs : ∀ t, FHTN43Backreaction.constraint a H s K Λ κ t = 0) : r = s := by
  funext t
  have h1 := hr t
  have h2 := hs t
  unfold FHTN43Backreaction.constraint at h1 h2
  have hm : κ * (r t - s t) = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left hκ)
end QBI
#print axioms QBI.weighted_sum_lipschitz
#print axioms QBI.causal_response_kernel
#print axioms QBI.feedback_preserves_injectivity
#print axioms QBI.feedback_no_finite_factor
#print axioms QBI.geometry_recovers_density

namespace QBIStability
theorem damped_energy_antitone {δ δ' δ'' : ℝ → ℝ} {γ Ω : ℝ} (hγ : 0 ≤ γ)
    (h1 : ∀ t, HasDerivAt δ (δ' t) t) (h2 : ∀ t, HasDerivAt δ' (δ'' t) t)
    (heq : ∀ t, δ'' t + γ * δ' t + Ω ^ 2 * δ t = 0) :
    Antitone (fun t => δ' t * δ' t + Ω ^ 2 * (δ t * δ t)) := by
  have hd : ∀ t, HasDerivAt (fun t => δ' t * δ' t + Ω ^ 2 * (δ t * δ t))
      ((δ'' t * δ' t + δ' t * δ'' t) + Ω ^ 2 * (δ' t * δ t + δ t * δ' t)) t := by
    intro t
    have ha : HasDerivAt (fun y => δ' y * δ' y) (δ'' t * δ' t + δ' t * δ'' t) t :=
      (h2 t).mul (h2 t)
    have hb : HasDerivAt (fun y => δ y * δ y) (δ' t * δ t + δ t * δ' t) t := (h1 t).mul (h1 t)
    exact ha.add (hb.const_mul (Ω ^ 2))
  refine antitone_of_hasDerivAt_nonpos hd (Pi.le_def.2 fun t => ?_)
  have e := heq t
  have hval : (δ'' t * δ' t + δ' t * δ'' t) + Ω ^ 2 * (δ' t * δ t + δ t * δ' t) =
      -(2 * (γ * (δ' t * δ' t))) := by
    linear_combination (2 * δ' t) * e
  have hnn : 0 ≤ γ * (δ' t * δ' t) := mul_nonneg hγ (mul_self_nonneg (δ' t))
  show (δ'' t * δ' t + δ' t * δ'' t) + Ω ^ 2 * (δ' t * δ t + δ t * δ' t) ≤ 0
  rw [hval]
  linarith

/-- Lyapunov stability: the amplitude stays bounded by the initial energy. -/
theorem damped_bounded {δ δ' δ'' : ℝ → ℝ} {γ Ω : ℝ} (hγ : 0 ≤ γ)
    (h1 : ∀ t, HasDerivAt δ (δ' t) t) (h2 : ∀ t, HasDerivAt δ' (δ'' t) t)
    (heq : ∀ t, δ'' t + γ * δ' t + Ω ^ 2 * δ t = 0) {t : ℝ} (ht : 0 ≤ t) :
    Ω ^ 2 * (δ t * δ t) ≤ δ' 0 * δ' 0 + Ω ^ 2 * (δ 0 * δ 0) := by
  have hE := damped_energy_antitone hγ h1 h2 heq ht
  have hsq : 0 ≤ δ' t * δ' t := mul_self_nonneg (δ' t)
  have hE' : δ' t * δ' t + Ω ^ 2 * (δ t * δ t) ≤ δ' 0 * δ' 0 + Ω ^ 2 * (δ 0 * δ 0) := hE
  linarith

theorem family_not_damped (γ c : ℝ) :
    (∀ t : ℝ, HasDerivAt (fun _ : ℝ => c) 0 t) ∧
      ∀ _t : ℝ, (0 : ℝ) + γ * 0 + (0 : ℝ) ^ 2 * c = 0 := by
  refine ⟨fun t => hasDerivAt_const (x := t) (c := c), fun _ => by ring⟩


end QBIStability
#print axioms QBIStability.damped_energy_antitone
#print axioms QBIStability.damped_bounded
#print axioms QBIStability.family_not_damped


namespace FHTContinuation
open Set Filter
open scoped NNReal Topology
variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E]
omit [NormedAlgebra ℝ E] in
theorem linear_lipschitz (A : ℝ → E) (K : ℝ≥0) (hK : ∀ t, ‖A t‖ ≤ K) (t : ℝ) :
    LipschitzWith K (fun x : E => A t*x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [dist_eq_norm, ← mul_sub]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hK t) (norm_nonneg _))

theorem global_unique (A U V : ℝ → E) (K : ℝ≥0) (hK : ∀ t, ‖A t‖ ≤ K)
    (hU : ∀ t, HasDerivAt U (A t*U t) t)
    (hV : ∀ t, HasDerivAt V (A t*V t) t) (s : ℝ) (h0 : U s = V s) : U = V := by
  apply ODE_solution_unique_univ (v := fun t x => A t*x) (s := fun _ => Set.univ) (K := K) (t₀ := s)
  · intro t
    exact (linear_lipschitz A K hK t).lipschitzOnWith
  · intro t
    exact ⟨hU t, mem_univ _⟩
  · intro t
    exact ⟨hV t, mem_univ _⟩
  · exact h0
end FHTContinuation
#print axioms FHTContinuation.linear_lipschitz
#print axioms FHTContinuation.global_unique

namespace QBIRank

/-- A causal observation family separates all finite coefficient vectors. -/
theorem causal_observation_injective (n : ℕ) (A : ℕ → ℕ → ℝ)
    (hd : ∀ i, i < n → A i i ≠ 0)
    (hz : ∀ i j, i < j → j < n → A i j = 0) :
    Function.Injective (fun x : Fin n → ℝ => fun i : Fin n =>
      ∑ j ∈ Finset.range n, A i.val j * (if hj : j < n then x ⟨j,hj⟩ else 0)) := by
  intro x y h
  let z : ℕ → ℝ := fun j => if hj : j < n then x ⟨j,hj⟩ - y ⟨j,hj⟩ else 0
  have he : ∀ i, i < n → ∑ j ∈ Finset.range n, A i j * z j = 0 := by
    intro i hi
    have hh := congrFun h (⟨i,hi⟩ : Fin n)
    have hs : ∑ j ∈ Finset.range n, A i j * z j =
        (∑ j ∈ Finset.range n, A i j * (if hj : j < n then x ⟨j,hj⟩ else 0)) -
        (∑ j ∈ Finset.range n, A i j * (if hj : j < n then y ⟨j,hj⟩ else 0)) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_range.mp hj
      simp only [z, dite_eq_left hj', mul_sub]
    rw [hs]
    exact sub_eq_zero.mpr hh
  have hk := QBI.causal_response_kernel n A z hd hz he
  funext i
  have hi := hk i.val i.isLt
  simpa [z, i.isLt, sub_eq_zero] using hi

/-- Observation injectivity implies response injectivity without requiring an inverse. -/
theorem observation_separates {X Y Z : Type*} (R : X → Y) (O : Y → Z)
    (h : Function.Injective (fun x => O (R x))) : Function.Injective R := by
  intro x y he
  exact h (congrArg O he)

/-- A finite-dimensional observation factor cannot hide arbitrarily many independent responses. -/
theorem observed_no_finite_factor {X Y Z V : Type*}
    [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    [AddCommGroup Z] [Module ℝ Z] [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (R : X →ₗ[ℝ] Y) (O : Y →ₗ[ℝ] Z) (E : X →ₗ[ℝ] V) (D : V →ₗ[ℝ] Y)
    (hf : R = D.comp E)
    (hw : ∀ n : ℕ, ∃ J : (Fin n → ℝ) →ₗ[ℝ] X,
      Function.Injective ((O.comp R).comp J)) : False := by
  apply QBI.no_finite_factor R E D hf
  intro n
  obtain ⟨J,hJ⟩ := hw n
  refine ⟨J, ?_⟩
  intro x y he
  exact hJ (congrArg O he)

/-- Quantitative separation survives a perturbation smaller than the lower response bound. -/
theorem robust_response_injective {X Y : Type*} [NormedAddCommGroup X]
    [NormedAddCommGroup Y] (B R : X → Y) (c δ : ℝ) (hδ : δ < c)
    (hB : ∀ x y, c * ‖x-y‖ ≤ ‖B x-B y‖)
    (hR : ∀ x y, ‖(B x-B y)-(R x-R y)‖ ≤ δ * ‖x-y‖) :
    Function.Injective R := by
  intro x y he
  by_contra hn
  have hp : 0 < ‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  have hh := hR x y
  rw [he, sub_self, sub_zero] at hh
  exact (not_lt_of_ge ((hB x y).trans hh)) (mul_lt_mul_of_pos_right hδ hp)

/-- A nonlinear feedback law retains distinguishability even with state-dependent sources,
provided the source can be reconstructed from the solution. -/
theorem nonlinear_reconstruction {X Y Z : Type*} (R : X → Y) (B : X → Z)
    (L : Y → Z) (hB : Function.Injective B) (h : ∀ x, L (R x) = B x) :
    Function.Injective R := by
  intro x y he
  apply hB
  exact (h x).symm.trans ((congrArg L he).trans (h y))

end QBIRank
#print axioms QBIRank.causal_observation_injective
#print axioms QBIRank.observation_separates
#print axioms QBIRank.observed_no_finite_factor
#print axioms QBIRank.robust_response_injective
#print axioms QBIRank.nonlinear_reconstruction

namespace FHTN2PositiveRigidity

theorem affine_nonnegative_zero (a b : ℝ) (h : ∀ t : ℝ, 0 ≤ a+t*b) : b = 0 := by
  by_contra hb
  have ht := h ((-a-1)/b)
  have he : (-a-1)/b*b = -a-1 := div_mul_cancel₀ _ hb
  rw [he] at ht
  linarith

theorem quadratic_null_cross (a b c : ℝ) (hc : c = 0)
    (h : ∀ t : ℝ, 0 ≤ a+t*b+t^2*c) : b = 0 := by
  apply affine_nonnegative_zero a b
  intro t
  simpa [hc] using h t

theorem midpoint_null (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : (a+b)/2 = 0) : a = 0 ∧ b = 0 := by
  constructor <;> linarith

section Algebra
variable {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]

def Positive (φ : A →ₗ[ℂ] ℂ) : Prop := ∀ a : A, 0 ≤ (φ (star a*a)).re

def Hermitian (φ : A →ₗ[ℂ] ℂ) : Prop := ∀ a : A, φ (star a) = star (φ a)

theorem null_mixed_real (φ : A →ₗ[ℂ] ℂ) (hp : Positive φ) (a b : A)
    (hb : (φ (star b*b)).re = 0) : (φ (star a*b + star b*a)).re = 0 := by
  apply quadratic_null_cross (φ (star a*a)).re _ (φ (star b*b)).re hb
  intro t
  have h := hp (a + (t : ℂ) • b)
  have he : star (a + (t : ℂ) • b) * (a + (t : ℂ) • b) =
      star a*a + (t : ℂ) • (star a*b + star b*a) + ((t : ℂ)^2) • (star b*b) := by
    rw [star_add,star_smul]
    have ht : star (t : ℂ) = (t : ℂ) := by simp
    rw [ht,add_mul,mul_add,mul_add]
    simp only [mul_smul_comm,smul_mul_assoc,smul_smul,smul_add,pow_two]
    abel
  rw [he] at h
  simpa only [map_add,map_smul,smul_eq_mul,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,pow_two,Complex.mul_im,zero_mul,mul_zero,sub_zero,add_zero] using h

theorem null_mixed (φ : A →ₗ[ℂ] ℂ) (hp : Positive φ) (hh : Hermitian φ) (a b : A)
    (hb : (φ (star b*b)).re = 0) : φ (star a*b) = 0 := by
  have hr := null_mixed_real φ hp a b hb
  have hi := null_mixed_real φ hp (Complex.I • a) b hb
  have hconj : φ (star b*a) = star (φ (star a*b)) := by
    simpa only [star_mul,star_star] using hh (star a*b)
  rw [map_add,hconj] at hr
  rw [star_smul,smul_mul_assoc,mul_smul_comm,map_add,map_smul,map_smul,hconj] at hi
  apply Complex.ext
  · simp [Complex.add_re] at hr
    simpa using hr
  · simp [smul_eq_mul,Complex.add_re,Complex.mul_re] at hi
    simpa using hi

end Algebra
end FHTN2PositiveRigidity

#print axioms FHTN2PositiveRigidity.affine_nonnegative_zero
#print axioms FHTN2PositiveRigidity.quadratic_null_cross
#print axioms FHTN2PositiveRigidity.midpoint_null
#print axioms FHTN2PositiveRigidity.null_mixed_real
#print axioms FHTN2PositiveRigidity.null_mixed


namespace QBIState

/-- Positive normalized functionals on a specified cone of positive tests. -/
def Admissible {A : Type*} [AddCommGroup A] [Module ℝ A]
    (unit : A) (positive : Set A) (p : A →ₗ[ℝ] ℝ) : Prop :=
  p unit = 1 ∧ ∀ a ∈ positive, 0 ≤ p a

theorem mixture_admissible {A : Type*} [AddCommGroup A] [Module ℝ A]
    (u : A) (P : Set A) (p q : A →ₗ[ℝ] ℝ) (t : ℝ)
    (hp : Admissible u P p) (hq : Admissible u P q) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    Admissible u P ((1-t) • p + t • q) := by
  constructor
  · simp [hp.1, hq.1]
  · intro a ha
    change 0 ≤ (1-t)*p a + t*q a
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) (hp.2 a ha)) (mul_nonneg ht (hq.2 a ha))

/-- A dominated signed perturbation gives a two-sided admissible interval. -/
theorem dominated_perturbation {A : Type*} [AddCommGroup A] [Module ℝ A]
    (u : A) (P : Set A) (p d : A →ₗ[ℝ] ℝ) (t C : ℝ)
    (hp : Admissible u P p) (hd : d u = 0)
    (hb : ∀ a ∈ P, |d a| ≤ C * p a) (ht : |t| * C ≤ 1) :
    Admissible u P (p + t • d) := by
  constructor
  · simp [hp.1, hd]
  · intro a ha
    change 0 ≤ p a + t*d a
    have h1 := mul_le_mul_of_nonneg_left (hb a ha) (abs_nonneg t)
    have h2 := mul_le_mul_of_nonneg_right ht (hp.2 a ha)
    have h3 : |t*d a| ≤ p a := by
      rw [abs_mul]
      calc
        abs t * abs (d a) ≤ abs t * (C * p a) := h1
        _ = (abs t * C) * p a := by ring
        _ ≤ p a := by simpa using h2
    linarith [(abs_le.mp h3).1]

/-- A finite positive mixture preserves every linear symmetry constraint. -/
theorem mixture_symmetry {A : Type*} [AddCommGroup A] [Module ℝ A]
    (p q : A →ₗ[ℝ] ℝ) (g : A → A) (t : ℝ)
    (hp : ∀ a, p (g a) = p a) (hq : ∀ a, q (g a) = q a) :
    ∀ a, ((1-t) • p + t • q) (g a) = ((1-t) • p + t • q) a := by
  intro a
  change (1-t)*p (g a) + t*q (g a) = (1-t)*p a + t*q a
  rw [hp, hq]

/-- An affine response to a state mixture retains its exact signed direction. -/
theorem mixture_response {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] (B : X →ₗ[ℝ] Y) (p d : X) (t : ℝ) :
    B (p + t • d) - B p = t • B d := by
  simp

/-- A positive scaling of an injective linear response remains injective. -/
theorem scaled_response_injective {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] (B : X →ₗ[ℝ] Y) (t : ℝ)
    (ht : t ≠ 0) (hB : Function.Injective B) :
    Function.Injective (fun x => t • B x) := by
  intro x y h
  apply hB
  have hh := congrArg (fun z : Y => t⁻¹ • z) h
  simpa [smul_smul, ht] using hh

/-- A finite-dimensional affine chart cannot identify distinct coefficients. -/
theorem affine_chart_injective {X Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    (B : X → Y) (p : Y) (t : ℝ) (ht : t ≠ 0) (hB : Function.Injective B) :
    Function.Injective (fun x => p + t • B x) := by
  intro x y h
  have hh := congrArg (fun z : Y => t⁻¹ • z) (add_left_cancel h)
  apply hB
  simpa [smul_smul, ht] using hh

/-- Exact reconstruction on a restricted admissible family. -/
theorem restricted_geometry_separates {X Y Z : Type*} (S : Set X)
    (R : X → Y) (B : X → Z) (L : Y → Z)
    (hB : Set.InjOn B S) (h : ∀ x ∈ S, L (R x) = B x) : Set.InjOn R S := by
  intro x hx y hy he
  apply hB hx hy
  rw [← h x hx, ← h y hy, he]

/-- An observable vanishing on all source variations cannot witness a rank. -/
theorem invisible_direction {X Y Z : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [AddCommGroup Z] [Module ℝ Z]
    (B : X →ₗ[ℝ] Y) (O : Y →ₗ[ℝ] Z) (d : X) (hd : d ≠ 0)
    (h : O (B d) = 0) : ¬ Function.Injective (O.comp B) := by
  intro hi
  apply hd
  apply hi
  simpa using h

end QBIState

#print axioms QBIState.mixture_admissible
#print axioms QBIState.dominated_perturbation
#print axioms QBIState.mixture_symmetry
#print axioms QBIState.mixture_response
#print axioms QBIState.scaled_response_injective
#print axioms QBIState.affine_chart_injective
#print axioms QBIState.restricted_geometry_separates
#print axioms QBIState.invisible_direction

namespace QBIMultiState

variable {A : Type*} [AddCommGroup A] [Module ℝ A]
variable {ι : Type*} [Fintype ι]
open scoped BigOperators

/-- Simultaneous perturbations with a shared positivity budget. -/
theorem budget_admissible (u : A) (P : Set A) (p : A →ₗ[ℝ] ℝ)
    (d : ι → A →ₗ[ℝ] ℝ) (t C : ι → ℝ)
    (hp : QBIState.Admissible u P p) (hd : ∀ i, d i u = 0)
    (hb : ∀ i a, a ∈ P → abs (d i a) ≤ C i * p a)
    (ht : ∑ i, abs (t i) * C i ≤ 1) :
    QBIState.Admissible u P (p + ∑ i, t i • d i) := by
  classical
  constructor
  · simp [hp.1, hd]
  · intro a ha
    have hterm (i : ι) : -(abs (t i) * C i * p a) ≤ t i * d i a := by
      have h := mul_le_mul_of_nonneg_left (hb i a ha) (abs_nonneg (t i))
      have h' : abs (t i * d i a) ≤ abs (t i) * C i * p a := by
        rw [abs_mul, mul_assoc]
        exact h
      linarith [(abs_le.mp h').1]
    have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hterm i)
    rw [Finset.sum_neg_distrib, ← Finset.sum_mul] at hs
    have hh := mul_le_mul_of_nonneg_right ht (hp.2 a ha)
    simp only [one_mul] at hh
    simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    linarith

/-- A uniform coefficient cube fits inside a finite positivity budget. -/
theorem cube_budget (t C : ι → ℝ) (r : ℝ)
    (hC : ∀ i, 0 ≤ C i) (ht : ∀ i, abs (t i) ≤ r)
    (hr : r * (∑ i, C i) ≤ 1) : ∑ i, abs (t i) * C i ≤ 1 := by
  classical
  calc
    _ ≤ ∑ i, r * C i := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (ht i) (hC i))
    _ = r * (∑ i, C i) := by rw [Finset.mul_sum]
    _ ≤ 1 := hr

/-- Finite perturbations preserve an invariant linear constraint. -/
theorem sum_symmetry (p : A →ₗ[ℝ] ℝ) (d : ι → A →ₗ[ℝ] ℝ)
    (t : ι → ℝ) (g : A → A) (hp : ∀ a, p (g a) = p a)
    (hd : ∀ i a, d i (g a) = d i a) (a : A) :
    (p + ∑ i, t i • d i) (g a) = (p + ∑ i, t i • d i) a := by
  classical
  simp [hp, hd]

end QBIMultiState

namespace QBIResponse

variable {X Y Z : Type*} [AddCommGroup X] [Module ℝ X]
  [AddCommGroup Y] [Module ℝ Y] [AddCommGroup Z] [Module ℝ Z]
variable {ι : Type*} [Fintype ι]
open scoped BigOperators

/-- Exact finite superposition of signed source variations. -/
theorem superposition (B : X →ₗ[ℝ] Y) (p : X) (d : ι → X) (t : ι → ℝ) :
    B (p + ∑ i, t i • d i) - B p = ∑ i, t i • B (d i) := by
  classical
  simp

/-- Independent source directions can be certified by dual observations. -/
theorem dual_separation (B : X →ₗ[ℝ] Y) (d : ι → X)
    (L : ι → Y →ₗ[ℝ] ℝ) [DecidableEq ι]
    (h : ∀ i j, L i (B (d j)) = if i = j then 1 else 0) :
    Function.Injective (fun t : ι → ℝ => ∑ j, t j • B (d j)) := by
  intro t s he
  funext i
  have hh := congrArg (fun y => L i y) he
  simpa [h, eq_comm] using hh

/- Reconstruction of the full source transfers separation to the geometry. -/
omit [AddCommGroup Z] [Module ℝ Z] in
theorem reconstructed_superposition (B : X →ₗ[ℝ] Y) (d : ι → X)
    (R : (ι → ℝ) → Z) (L : Z → Y)
    (h : ∀ t, L (R t) = ∑ i, t i • B (d i))
    (hi : Function.Injective (fun t : ι → ℝ => ∑ i, t i • B (d i))) :
    Function.Injective R := by
  intro t s he
  apply hi
  change (∑ i, t i • B (d i)) = (∑ i, s i • B (d i))
  rw [← h t, ← h s, he]

/-- A differentiable factorization with a finite-dimensional intermediate
    space is obstructed whenever its derivative is injective on a larger space.
    The derivative factorization itself is an explicit hypothesis here. -/
theorem derivative_dimension_obstruction [FiniteDimensional ℝ X]
    [FiniteDimensional ℝ Y] (E : X →ₗ[ℝ] Y) (D : Y →ₗ[ℝ] Z)
    (h : Module.finrank ℝ Y < Module.finrank ℝ X) :
    ¬ Function.Injective (D.comp E) := by
  intro hi
  have he : Function.Injective E := by
    intro x y heq
    apply hi
    change D (E x) = D (E y)
    rw [heq]
  exact (not_le_of_gt h) (LinearMap.finrank_le_finrank_of_injective he)

end QBIResponse

#print axioms QBIMultiState.budget_admissible
#print axioms QBIMultiState.cube_budget
#print axioms QBIMultiState.sum_symmetry
#print axioms QBIResponse.superposition
#print axioms QBIResponse.dual_separation
#print axioms QBIResponse.reconstructed_superposition
#print axioms QBIResponse.derivative_dimension_obstruction

namespace QBIFHTRegularity
open scoped Topology BigOperators
theorem smooth_series {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f : ℕ → X → ℂ) (b : ℕ → ℕ → ℝ)
    (hf : ∀ i, ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (f i))
    (hb : ∀ k, Summable (b k))
    (hd : ∀ k i x, ‖iteratedFDeriv ℝ k (f i) x‖ ≤ b k i) :
    ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (fun x => ∑' i, f i x) := by
  exact contDiff_tsum (N := (⊤ : ENat)) hf (fun k _ => hb k) (fun k i x _ => hd k i x)

end QBIFHTRegularity
#print axioms QBIFHTRegularity.smooth_series

namespace QBISimplex
open scoped BigOperators
variable {A : Type*} [AddCommGroup A] [Module ℝ A]
variable {ι : Type*} [Fintype ι]

/-- A finite probability mixture of positive normalized states is admissible. -/
theorem finite_mixture (u : A) (P : Set A) (q : ι → A →ₗ[ℝ] ℝ)
    (w : ι → ℝ) (hq : ∀ i, QBIState.Admissible u P (q i))
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    QBIState.Admissible u P (∑ i, w i • q i) := by
  classical
  constructor
  · simpa [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, fun i => (hq i).1] using hs
  · intro a ha
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) ((hq i).2 a ha))

/-- Differences of positive states are dominated by their sum on positive tests. -/
theorem difference_bound (u : A) (P : Set A) (p q : A →ₗ[ℝ] ℝ)
    (hp : QBIState.Admissible u P p) (hq : QBIState.Admissible u P q)
    (a : A) (ha : a ∈ P) : abs ((p-q) a) ≤ (p+q) a := by
  change abs (p a - q a) ≤ p a + q a
  apply abs_le.mpr
  constructor <;> linarith [hp.2 a ha, hq.2 a ha]

/-- Differences preserve normalization to first order. -/
theorem difference_normalization (u : A) (P : Set A) (p q : A →ₗ[ℝ] ℝ)
    (hp : QBIState.Admissible u P p) (hq : QBIState.Admissible u P q) :
    (p-q) u = 0 := by
  simp [hp.1, hq.1]

/-- A uniform mixture dominates every constituent on positive tests. -/
theorem constituent_bound (u : A) (P : Set A) (q : ι → A →ₗ[ℝ] ℝ)
    (hq : ∀ i, QBIState.Admissible u P (q i)) (i : ι) (a : A) (ha : a ∈ P) :
    q i a ≤ ∑ j, q j a := by
  classical
  exact Finset.single_le_sum (fun j _ => (hq j).2 a ha) (Finset.mem_univ i)

end QBISimplex

namespace QBIRegularVariation
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Smooth kernel differences form an additive class. This is not a wavefront theorem. -/
theorem smooth_difference_transitive (f g h : X → ℝ)
    (hfg : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (fun x => f x - g x))
    (hgh : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (fun x => g x - h x)) :
    ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (fun x => f x - h x) := by
  convert hfg.add hgh using 1
  funext x
  ring

theorem smooth_difference_symmetric (f g : X → ℝ)
    (h : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (fun x => f x - g x)) :
    ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (fun x => g x - f x) := by
  convert h.neg using 1
  funext x
  ring

/-- Affine interpolation preserves the smooth difference from a reference. -/
theorem smooth_affine_difference (f g : X → ℝ) (t : ℝ)
    (h : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (fun x => g x - f x)) :
    ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (fun x => (1-t)*f x + t*g x - f x) := by
  have hh := (contDiff_const : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (fun _ : X => t)).mul h
  convert hh using 1
  funext x
  ring

end QBIRegularVariation

#print axioms QBISimplex.finite_mixture
#print axioms QBISimplex.difference_bound
#print axioms QBISimplex.difference_normalization
#print axioms QBISimplex.constituent_bound
#print axioms QBIRegularVariation.smooth_difference_transitive
#print axioms QBIRegularVariation.smooth_difference_symmetric
#print axioms QBIRegularVariation.smooth_affine_difference

namespace QBIWitness
open scoped BigOperators

/-- Finite diagonal density matrices: explicit positive normalized weights.
    This is a finite state model, not a construction of a field Hadamard state. -/
def weights {n : ℕ} (t : Fin n → ℝ) : Option (Fin n) → ℝ
  | none => 1 - ∑ i, t i
  | some i => t i

theorem weights_positive {n : ℕ} (t : Fin n → ℝ)
    (ht : ∀ i, 0 ≤ t i) (hs : ∑ i, t i ≤ 1) : ∀ j, 0 ≤ weights t j := by
  intro j
  cases j with
  | none => exact sub_nonneg.mpr hs
  | some i => exact ht i

theorem weights_normalized {n : ℕ} (t : Fin n → ℝ) :
    weights t none + ∑ i, weights t (some i) = 1 := by
  simp [weights]

theorem weights_injective (n : ℕ) : Function.Injective (@weights n) := by
  intro t s h
  funext i
  exact congrFun h (some i)

/-- A finite family of affine observations separates the explicit simplex. -/
theorem affine_observations {n : ℕ} (c : Fin n → ℝ) (t : Fin n → ℝ)
    (hc : ∀ i, c i ≠ 0) : Function.Injective (fun s : Fin n → ℝ => fun i => c i * (s i - t i)) := by
  intro x y h
  funext i
  have hi := congrFun h i
  have hh : c i * (x i - y i) = 0 := by
    change c i * (x i - t i) = c i * (y i - t i) at hi
    linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (hc i))

/-- An explicit causal response basis: truncated sums with nonzero diagonal. -/
theorem prefix_response_injective (n : ℕ) :
    Function.Injective (fun t : Fin n → ℝ => fun i : Fin n =>
      ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≤ i), t j) := by
  classical
  intro t s h
  funext i
  have aux : ∀ k : ℕ, ∀ j : Fin n, j.val = k → t j = s j := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro j hj
      let F := Finset.univ.filter (fun l : Fin n => l ≤ j)
      have hm : j ∈ F := by simp [F]
      have he : ∑ l ∈ F, t l = ∑ l ∈ F, s l := congrFun h j
      have hr : ∑ l ∈ F.erase j, t l = ∑ l ∈ F.erase j, s l := by
        apply Finset.sum_congr rfl
        intro l hl
        have hn := (Finset.mem_erase.mp hl).1
        have hle := (Finset.mem_filter.mp (Finset.mem_erase.mp hl).2).2
        have hlt : l.val < k := by
          have hlt' : l < j := lt_of_le_of_ne hle hn
          exact hj ▸ hlt'
        exact ih l.val hlt l rfl
      have ht := Finset.sum_erase_add F t hm
      have hs := Finset.sum_erase_add F s hm
      linarith
  exact aux i.val i rfl

/-- A reconstructed finite state chart transfers its exact separation to geometry. -/
theorem reconstructed_weights {n : ℕ} {G : Type*} (R : (Fin n → ℝ) → G)
    (L : G → Option (Fin n) → ℝ) (h : ∀ t, L (R t) = weights t) :
    Function.Injective R := by
  intro t s he
  apply weights_injective n
  rw [← h t, ← h s, he]

/-- A finite simplex has a strictly positive uniform coefficient budget. -/
theorem positive_budget (n : ℕ) : ∃ r : ℝ, 0 < r ∧ (n : ℝ) * r < 1 := by
  refine ⟨1 / ((n : ℝ) + 1), by positivity, ?_⟩
  have hp : 0 < (n : ℝ) + 1 := by positivity
  rw [mul_one_div, div_lt_iff₀ hp]
  linarith

end QBIWitness

#print axioms QBIWitness.weights_positive
#print axioms QBIWitness.weights_normalized
#print axioms QBIWitness.weights_injective
#print axioms QBIWitness.affine_observations
#print axioms QBIWitness.prefix_response_injective
#print axioms QBIWitness.reconstructed_weights
#print axioms QBIWitness.positive_budget

namespace QBICausalConstruction
open scoped BigOperators

/-- Continuous delayed ramp, rather than a stipulated response matrix. -/
def ramp (a t : ℝ) : ℝ := max 0 (t - a)

theorem ramp_before (a t : ℝ) (h : t ≤ a) : ramp a t = 0 := by
  exact max_eq_left (sub_nonpos.mpr h)

theorem ramp_after (a t : ℝ) (h : a ≤ t) : ramp a t = t - a := by
  exact max_eq_right (sub_nonneg.mpr h)

theorem ramp_continuous (a : ℝ) : Continuous (ramp a) := by
  unfold ramp
  fun_prop

theorem ramp_nonnegative (a t : ℝ) : 0 ≤ ramp a t := by
  exact le_max_left _ _

/-- Integer-spaced delays and intermediate observations give an exact causal matrix. -/
theorem delayed_upper_zero (i j : ℕ) (h : i < j) :
    ramp (j : ℝ) ((i : ℝ) + 1 / 2) = 0 := by
  apply ramp_before
  have hh : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt h)
  linarith

theorem delayed_diagonal (i : ℕ) :
    ramp (i : ℝ) ((i : ℝ) + 1 / 2) = 1 / 2 := by
  rw [ramp_after _ _ (by linarith)]
  ring

/-- A smooth polynomial onset surrogate: zero before onset, positive afterwards.
    No claim of infinite differentiability is made. -/
def powerRamp (k : ℕ) (a t : ℝ) : ℝ := ramp a t ^ (k + 1)

theorem powerRamp_before (k : ℕ) (a t : ℝ) (h : t ≤ a) :
    powerRamp k a t = 0 := by
  simp [powerRamp, ramp_before a t h]

theorem powerRamp_positive (k : ℕ) (a t : ℝ) (h : a < t) :
    0 < powerRamp k a t := by
  unfold powerRamp
  rw [ramp_after a t h.le]
  exact pow_pos (sub_pos.mpr h) _

theorem powerRamp_continuous (k : ℕ) (a : ℝ) : Continuous (powerRamp k a) := by
  exact (ramp_continuous a).pow _

end QBICausalConstruction

namespace QBIQuadraticSource

/-- Polarization of a symmetric bilinear source: an algebraic model of
    the state-dependent classical contribution to a quadratic observable. -/
theorem quadratic_variation {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (x y : V) (t : ℝ)
    (hs : B y x = B x y) :
    B (x + t • y) (x + t • y) = B x x + 2 * t * B x y + t^2 * B y y := by
  simp [map_add, map_smul, hs, smul_eq_mul]
  ring

/-- Opposite displacements cancel the quadratic remainder exactly. -/
theorem central_variation {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (x y : V) (t : ℝ)
    (hs : B y x = B x y) :
    B (x + t • y) (x + t • y) - B (x + (-t) • y) (x + (-t) • y) =
      4 * t * B x y := by
  rw [quadratic_variation B x y t hs, quadratic_variation B x y (-t) hs]
  ring

end QBIQuadraticSource

#print axioms QBICausalConstruction.ramp_before
#print axioms QBICausalConstruction.ramp_after
#print axioms QBICausalConstruction.ramp_continuous
#print axioms QBICausalConstruction.ramp_nonnegative
#print axioms QBICausalConstruction.delayed_upper_zero
#print axioms QBICausalConstruction.delayed_diagonal
#print axioms QBICausalConstruction.powerRamp_before
#print axioms QBICausalConstruction.powerRamp_positive
#print axioms QBICausalConstruction.powerRamp_continuous
#print axioms QBIQuadraticSource.quadratic_variation
#print axioms QBIQuadraticSource.central_variation

namespace QBICoherentKernel
open scoped BigOperators

/-- Finite sums of real rank-one covariance increments. -/
def increment {X ι : Type*} [Fintype ι] (w : ι → ℝ) (f : ι → X → ℝ)
    (x y : X) : ℝ := ∑ i, w i * f i x * f i y

theorem increment_symmetry {X ι : Type*} [Fintype ι] (w : ι → ℝ)
    (f : ι → X → ℝ) (x y : X) : increment w f x y = increment w f y x := by
  unfold increment
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem increment_diagonal_nonnegative {X ι : Type*} [Fintype ι]
    (w : ι → ℝ) (f : ι → X → ℝ) (hw : ∀ i, 0 ≤ w i) (x : X) :
    0 ≤ increment w f x x := by
  unfold increment
  apply Finset.sum_nonneg
  intro i _
  calc
    0 ≤ w i * (f i x)^2 := mul_nonneg (hw i) (sq_nonneg _)
    _ = w i * f i x * f i x := by ring

/-- Positivity on arbitrary finite real test combinations. -/
theorem covariance_positive {ι J : Type*} [Fintype ι] [Fintype J]
    (w : ι → ℝ) (f : ι → J → ℝ) (c : J → ℝ) (hw : ∀ i, 0 ≤ w i) :
    0 ≤ ∑ i, w i * (∑ j, c j * f i j)^2 := by
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (sq_nonneg _))

/-- A finite coherent increment is smooth on the product domain. -/
theorem increment_smooth {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Fintype ι] (w : ι → ℝ) (f : ι → X → ℝ)
    (hf : ∀ i, ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (f i)) :
    ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (fun z : X × X => increment w f z.1 z.2) := by
  unfold increment
  apply ContDiff.sum
  intro i _
  exact (contDiff_const.mul ((hf i).comp contDiff_fst)).mul ((hf i).comp contDiff_snd)

/-- A linear field equation annihilates the covariance in each argument
    when all constituent classical solutions satisfy that equation. -/
theorem bisolution_left {V W ι : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] [Fintype ι]
    (P : V →ₗ[ℝ] W) (f : ι → V) (c : ι → ℝ) (hf : ∀ i, P (f i) = 0) :
    P (∑ i, c i • f i) = 0 := by
  simp [hf]

/-- Local quadratic energy separates modes with disjoint observation jets. -/
theorem jet_energy_separation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u v : ι → ι → ℝ) (hu : ∀ i j, u i j = if i = j then 1 else 0)
    (hv : ∀ i j, v i j = 0) (w : ι → ℝ) (i : ι) :
    (∑ j, w j * ((u i j)^2 + (v i j)^2)) = w i := by
  classical
  simp [hu, hv, eq_comm]

/-- Rank follows from actual localized jet witnesses, rather than a stipulated
    independent source map. The existence of field solutions with these jets
    is a separate PDE obligation. -/
theorem jet_source_injective {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u v : ι → ι → ℝ) (hu : ∀ i j, u i j = if i = j then 1 else 0)
    (hv : ∀ i j, v i j = 0) :
    Function.Injective (fun w : ι → ℝ => fun i => ∑ j, w j * ((u i j)^2 + (v i j)^2)) := by
  intro w z h
  funext i
  have hi := congrFun h i
  change (∑ j, w j * ((u i j)^2 + (v i j)^2)) =
    (∑ j, z j * ((u i j)^2 + (v i j)^2)) at hi
  rw [jet_energy_separation u v hu hv w i, jet_energy_separation u v hu hv z i] at hi
  exact hi

end QBICoherentKernel

#print axioms QBICoherentKernel.increment_symmetry
#print axioms QBICoherentKernel.increment_diagonal_nonnegative
#print axioms QBICoherentKernel.covariance_positive
#print axioms QBICoherentKernel.increment_smooth
#print axioms QBICoherentKernel.bisolution_left
#print axioms QBICoherentKernel.jet_energy_separation
#print axioms QBICoherentKernel.jet_source_injective

namespace FHTN2Microlocal
open scoped FourierTransform
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

def RapidOn (S : Set X) (f : X → ℂ) : Prop :=
  ∀ n : ℕ, ∃ C : ℝ, ∀ x ∈ S, ‖x‖^n * ‖f x‖ ≤ C

omit [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem rapid_restrict {S U : Set X} {f : X → ℂ} (h : RapidOn U f) (hS : S ⊆ U) : RapidOn S f := by
  intro n
  obtain ⟨C,hC⟩ := h n
  exact ⟨C, fun x hx => hC x (hS hx)⟩

omit [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem rapid_add {S : Set X} {f g : X → ℂ} (hf : RapidOn S f) (hg : RapidOn S g) :
    RapidOn S (fun x => f x + g x) := by
  intro n
  obtain ⟨A,hA⟩ := hf n
  obtain ⟨B,hB⟩ := hg n
  refine ⟨A+B, fun x hx => ?_⟩
  calc
    ‖x‖^n * ‖f x+g x‖ ≤ ‖x‖^n * (‖f x‖+‖g x‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg (norm_nonneg _) _)
    _ = ‖x‖^n * ‖f x‖ + ‖x‖^n * ‖g x‖ := by ring
    _ ≤ A+B := add_le_add (hA x hx) (hB x hx)

omit [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem rapid_neg {S : Set X} {f : X → ℂ} (hf : RapidOn S f) : RapidOn S (fun x => -f x) := by
  intro n
  obtain ⟨C,hC⟩ := hf n
  exact ⟨C, fun x hx => by simpa only [norm_neg] using hC x hx⟩

omit [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem rapid_perturbation {S : Set X} {f g : X → ℂ} (hg : RapidOn S g) :
    RapidOn S (fun x => f x+g x) ↔ RapidOn S f := by
  constructor
  · intro h
    have he := rapid_add h (rapid_neg hg)
    simpa only [add_neg_cancel_right] using he
  · intro h
    exact rapid_add h hg

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem schwartz_rapid (f : SchwartzMap X ℂ) (S : Set X) : RapidOn S f := by
  intro n
  exact ⟨SchwartzMap.seminorm ℂ n 0 f, fun x _ => SchwartzMap.norm_pow_mul_le_seminorm ℂ f n x⟩

theorem localized_fourier_rapid (f χ : X → ℂ)
    (hf : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) f)
    (hc : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) χ) (hs : HasCompactSupport χ)
    (S : Set X) : RapidOn S (FourierTransform.fourier (fun x => χ x * f x)) := by
  let ψ : SchwartzMap X ℂ := (hs.mul_right (f' := f)).toSchwartzMap (hc.mul hf)
  have he : (ψ : X → ℂ) = fun x => χ x*f x := rfl
  have h := schwartz_rapid (FourierTransform.fourier ψ) S
  rw [← he]
  simpa only [SchwartzMap.fourier_coe] using h

theorem localized_transfer (f χ A B : X → ℂ)
    (hf : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) f)
    (hc : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) χ) (hs : HasCompactSupport χ)
    (hAB : ∀ x, A x = B x + FourierTransform.fourier (fun y => χ y*f y) x)
    (S : Set X) : RapidOn S A ↔ RapidOn S B := by
  rw [show A = fun x => B x + FourierTransform.fourier (fun y => χ y*f y) x from funext hAB]
  exact rapid_perturbation (localized_fourier_rapid f χ hf hc hs S)

end FHTN2Microlocal

#print axioms FHTN2Microlocal.rapid_restrict
#print axioms FHTN2Microlocal.rapid_add
#print axioms FHTN2Microlocal.rapid_neg
#print axioms FHTN2Microlocal.rapid_perturbation
#print axioms FHTN2Microlocal.schwartz_rapid
#print axioms FHTN2Microlocal.localized_fourier_rapid
#print axioms FHTN2Microlocal.localized_transfer

namespace FHTN3Wavefront
open MeasureTheory Filter Topology FHTN2Microlocal
open scoped FourierTransform
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

structure Cutoff (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  value : X → ℂ
  smooth : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) value
  compact : HasCompactSupport value

def oscillation (ξ : X) (x : X) : ℂ :=
  Complex.exp (Complex.I * ↑(-(2 * Real.pi * inner ℝ x ξ)))

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem oscillation_smooth (ξ : X) : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (oscillation ξ) := by
  unfold oscillation
  have h : ContDiff ℝ ((⊤ : ENat) : WithTop ENat)
      (fun x : X => -(2 * Real.pi * inner ℝ x ξ)) := by
    have hi : ContDiff ℝ ((⊤ : ENat) : WithTop ENat)
        (fun x : X => inner ℝ x ξ) := (Function.hasTemperateGrowth_inner_left ξ).1
    exact (contDiff_const.mul hi).neg
  exact Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp h))

def localizedTest (χ : Cutoff X) (ξ : X) : SchwartzMap X ℂ :=
  (χ.compact.mul_right (f' := oscillation ξ)).toSchwartzMap (χ.smooth.mul (oscillation_smooth ξ))

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem localized_test_apply (χ : Cutoff X) (ξ x : X) : localizedTest χ ξ x = χ.value x * oscillation ξ x := rfl

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem localized_test_compact (χ : Cutoff X) (ξ : X) : HasCompactSupport (localizedTest χ ξ : X → ℂ) :=
  χ.compact.mul_right

def amplitude (u : TemperedDistribution X ℂ) (χ : Cutoff X) (ξ : X) : ℂ := u (localizedTest χ ξ)

def IsOpenCone (Γ : Set X) : Prop := IsOpen Γ ∧ ∀ ξ ∈ Γ, ∀ r : ℝ, 0 < r → r • ξ ∈ Γ

def RegularAt (u : TemperedDistribution X ℂ) (x ξ : X) : Prop :=
  ∃ χ : Cutoff X, (∀ᶠ y in 𝓝 x, χ.value y = 1) ∧
    ∃ Γ : Set X, IsOpenCone Γ ∧ ξ ∈ Γ ∧ RapidOn Γ (amplitude u χ)

def wavefront (u : TemperedDistribution X ℂ) : Set (X × X) :=
  {p | p.2 ≠ 0 ∧ ¬ RegularAt u p.1 p.2}

def SmoothDifference (u v : TemperedDistribution X ℂ) (K : X → ℂ) : Prop :=
  ∀ f : SchwartzMap X ℂ, HasCompactSupport (f : X → ℂ) → u f - v f = ∫ x, f x * K x

theorem localized_difference (u v : TemperedDistribution X ℂ) (K : X → ℂ)
    (h : SmoothDifference u v K) (χ : Cutoff X) (ξ : X) :
    amplitude u χ ξ = amplitude v χ ξ + FourierTransform.fourier (fun x => χ.value x * K x) ξ := by
  have he := h (localizedTest χ ξ) (localized_test_compact χ ξ)
  have hF : u (localizedTest χ ξ) - v (localizedTest χ ξ) =
      FourierTransform.fourier (fun x => χ.value x * K x) ξ := by
    rw [he,Real.fourier_eq']
    apply integral_congr_ae
    filter_upwards with x
    simp only [localized_test_apply,oscillation,smul_eq_mul]
    ring
  change u (localizedTest χ ξ) = v (localizedTest χ ξ) + _
  calc
    _ = v (localizedTest χ ξ) + (u (localizedTest χ ξ) - v (localizedTest χ ξ)) := by ring
    _ = _ := by rw [hF]

theorem regularAt_smooth_transfer (u v : TemperedDistribution X ℂ) (K : X → ℂ)
    (hK : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) K) (h : SmoothDifference u v K) (x ξ : X) :
    RegularAt u x ξ ↔ RegularAt v x ξ := by
  constructor
  · rintro ⟨χ,hχ,Γ,hΓ,hξ,hR⟩
    exact ⟨χ,hχ,Γ,hΓ,hξ,(localized_transfer K χ.value (amplitude u χ) (amplitude v χ) hK χ.smooth χ.compact
      (localized_difference u v K h χ) Γ).mp hR⟩
  · rintro ⟨χ,hχ,Γ,hΓ,hξ,hR⟩
    exact ⟨χ,hχ,Γ,hΓ,hξ,(localized_transfer K χ.value (amplitude u χ) (amplitude v χ) hK χ.smooth χ.compact
      (localized_difference u v K h χ) Γ).mpr hR⟩

theorem wavefront_smooth_transfer (u v : TemperedDistribution X ℂ) (K : X → ℂ)
    (hK : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) K) (h : SmoothDifference u v K) :
    wavefront u = wavefront v := by
  ext p
  change (p.2 ≠ 0 ∧ ¬ RegularAt u p.1 p.2) ↔ (p.2 ≠ 0 ∧ ¬ RegularAt v p.1 p.2)
  rw [regularAt_smooth_transfer u v K hK h]

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem wavefront_nonzero (u : TemperedDistribution X ℂ) (p : X × X) (h : p ∈ wavefront u) : p.2 ≠ 0 := h.1

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem regularAt_positive_scale (u : TemperedDistribution X ℂ) (x ξ : X) (r : ℝ) (hr : 0 < r) :
    RegularAt u x ξ ↔ RegularAt u x (r • ξ) := by
  constructor
  · rintro ⟨χ,hχ,Γ,hΓ,hξ,hR⟩
    exact ⟨χ,hχ,Γ,hΓ,hΓ.2 ξ hξ r hr,hR⟩
  · rintro ⟨χ,hχ,Γ,hΓ,hξ,hR⟩
    have hh := hΓ.2 (r • ξ) hξ r⁻¹ (inv_pos.mpr hr)
    rw [smul_smul,inv_mul_cancel₀ (ne_of_gt hr),one_smul] at hh
    exact ⟨χ,hχ,Γ,hΓ,hh,hR⟩

end FHTN3Wavefront

#print axioms FHTN3Wavefront.oscillation_smooth
#print axioms FHTN3Wavefront.localized_test_apply
#print axioms FHTN3Wavefront.localized_test_compact
#print axioms FHTN3Wavefront.localized_difference
#print axioms FHTN3Wavefront.regularAt_smooth_transfer
#print axioms FHTN3Wavefront.wavefront_smooth_transfer
#print axioms FHTN3Wavefront.wavefront_nonzero
#print axioms FHTN3Wavefront.regularAt_positive_scale

namespace FHTN38Ward
set_option maxHeartbeats 20000000

def energy (a E : ℝ → ℝ) (t : ℝ) : ℝ := E t/(a t)^4
def pressure (a M E S : ℝ → ℝ) (t : ℝ) : ℝ := (E t-M t*S t)/(3*(a t)^4)
def trace (a M S : ℝ → ℝ) (t : ℝ) : ℝ := -(M t*S t)/(a t)^4

theorem reconstructed_trace (a M E S : ℝ → ℝ) (t : ℝ) (ha : a t≠0) :
    -energy a E t+3*pressure a M E S t=trace a M S t := by
  unfold energy pressure trace
  field_simp [ha]
  ring

theorem energy_derivative (a E : ℝ → ℝ) (t da dE : ℝ) (ha : a t≠0)
    (hA : HasDerivAt a da t) (hE : HasDerivAt E dE t) :
    HasDerivAt (energy a E) (dE/(a t)^4-4*da*E t/(a t)^5) t := by
  have h := hE.div (hA.pow 4) (pow_ne_zero 4 ha)
  change HasDerivAt (energy a E) _ t at h
  convert h using 1
  norm_num
  field_simp [ha]

theorem conformal_ward (a M E S : ℝ → ℝ) (m t da : ℝ) (ha : a t≠0)
    (hA : HasDerivAt a da t) (hM : M=fun u=>m*a u)
    (hE : HasDerivAt E (m*da*S t) t) :
    deriv (energy a E) t+3*(da/a t)*(energy a E t+pressure a M E S t)=0 := by
  rw [(energy_derivative a E t da _ ha hA hE).deriv,hM]
  unfold energy pressure
  field_simp [ha]
  ring

theorem mass_profile_derivative (a M : ℝ → ℝ) (m t da : ℝ) (hA : HasDerivAt a da t)
    (hM : M=fun u=>m*a u) : deriv M t=m*da := by
  rw [hM]
  exact (hA.const_mul m).deriv

theorem weighted_trace_derivative (a R : ℝ → ℝ) (t da dR A : ℝ) (ha : a t≠0)
    (hA : HasDerivAt a da t) (hR : HasDerivAt R dR t)
    (h : dR+(da/a t)*(4*R t+A)=0) :
    HasDerivAt (fun u=>a u^4*R u) (-(a t)^3*da*A) t := by
  have he : a t*dR+da*(4*R t+A)=0 := by
    have ht := congrArg (fun x : ℝ=>a t*x) h
    field_simp [ha] at ht
    nlinarith only [ht]
  have hd := (hA.pow 4).mul hR
  have hz : 4*(a t)^3*da*R t+(a t)^4*dR = -(a t)^3*da*A := by
    calc
      _ = (a t)^3*(a t*dR+da*(4*R t+A))-(a t)^3*da*A := by ring
      _ = _ := by rw [he]; ring
  apply hd.congr_deriv
  norm_num
  linear_combination hz

theorem same_trace_weighted_difference (a R Q : ℝ → ℝ) (t da dR dQ A : ℝ) (ha : a t≠0)
    (hA : HasDerivAt a da t) (hR : HasDerivAt R dR t) (hQ : HasDerivAt Q dQ t)
    (hr : dR+(da/a t)*(4*R t+A)=0) (hq : dQ+(da/a t)*(4*Q t+A)=0) :
    HasDerivAt (fun u=>a u^4*(R u-Q u)) 0 t := by
  have h := (weighted_trace_derivative a R t da dR A ha hA hR hr).sub
    (weighted_trace_derivative a Q t da dQ A ha hA hQ hq)
  have hd := h.congr_deriv (sub_self (-(a t)^3*da*A))
  convert hd using 1
  funext u
  change a u^4*(R u-Q u) = a u^4*R u-a u^4*Q u
  ring

theorem same_trace_radiation (a R Q da dR dQ A : ℝ → ℝ) (ha : ∀ t,a t≠0)
    (hA : ∀ t,HasDerivAt a (da t) t) (hR : ∀ t,HasDerivAt R (dR t) t) (hQ : ∀ t,HasDerivAt Q (dQ t) t)
    (hr : ∀ t,dR t+(da t/a t)*(4*R t+A t)=0) (hq : ∀ t,dQ t+(da t/a t)*(4*Q t+A t)=0) :
    ∃ C : ℝ,∀ t,R t-Q t=C/(a t)^4 := by
  let F := fun u=>a u^4*(R u-Q u)
  have h (t : ℝ) : HasDerivAt F 0 t := same_trace_weighted_difference a R Q t (da t) (dR t) (dQ t) (A t) (ha t) (hA t) (hR t) (hQ t) (hr t) (hq t)
  refine ⟨F 0,?_⟩
  intro t
  have he := is_const_of_deriv_eq_zero (fun u=>(h u).differentiableAt) (fun u=>(h u).deriv) t 0
  apply (eq_div_iff (pow_ne_zero 4 (ha t))).2
  change a t^4*(R t-Q t)=F 0 at he
  simpa only [mul_comm] using he

theorem same_trace_initial_unique (a R Q da dR dQ A : ℝ → ℝ) (ha : ∀ t,a t≠0)
    (hA : ∀ t,HasDerivAt a (da t) t) (hR : ∀ t,HasDerivAt R (dR t) t) (hQ : ∀ t,HasDerivAt Q (dQ t) t)
    (hr : ∀ t,dR t+(da t/a t)*(4*R t+A t)=0) (hq : ∀ t,dQ t+(da t/a t)*(4*Q t+A t)=0)
    (t₀ : ℝ) (h₀ : R t₀=Q t₀) : R=Q := by
  obtain ⟨C,hC⟩ := same_trace_radiation a R Q da dR dQ A ha hA hR hQ hr hq
  have hz := hC t₀
  rw [h₀,sub_self] at hz
  have hc : C=0 := (div_eq_zero_iff.mp hz.symm).resolve_right (pow_ne_zero 4 (ha t₀))
  funext t
  exact sub_eq_zero.mp (by simpa [hc] using hC t)

end FHTN38Ward

#print axioms FHTN38Ward.reconstructed_trace
#print axioms FHTN38Ward.energy_derivative
#print axioms FHTN38Ward.conformal_ward
#print axioms FHTN38Ward.mass_profile_derivative
#print axioms FHTN38Ward.weighted_trace_derivative
#print axioms FHTN38Ward.same_trace_weighted_difference
#print axioms FHTN38Ward.same_trace_radiation
#print axioms FHTN38Ward.same_trace_initial_unique

namespace QBIR10
open scoped BigOperators

/-- Spatial translation invariance of a difference kernel, independent of dynamics. -/
theorem translation_kernel {V : Type*} [AddCommGroup V] (K : V → ℝ)
    (x y a : V) : K ((x+a)-(y+a)) = K (x-y) := by
  congr 1
  abel

/-- A radial kernel is invariant under any transformation preserving the norm. -/
theorem radial_kernel {V : Type*} [NormedAddCommGroup V] (K : ℝ → ℝ)
    (T : V → V) (hT : ∀ x, ‖T x‖ = ‖x‖) (x : V) :
    K ‖T x‖ = K ‖x‖ := by rw [hT]

/-- Independent source responses survive multiplication by a nowhere-zero scale. -/
theorem scale_response {I : Type*} (a : I → ℝ) (ha : ∀ i, a i ≠ 0)
    {X : Type*} (R : X → I → ℝ) (hR : Function.Injective R) :
    Function.Injective (fun x i => a i * R x i) := by
  intro x y h
  apply hR
  funext i
  exact mul_left_cancel₀ (ha i) (congrFun h i)

/-- Fixed-background source differences cannot be removed by a common counterterm. -/
theorem counterterm_response {I X : Type*} (C : I → ℝ) (R : X → I → ℝ)
    (hR : Function.Injective R) : Function.Injective (fun x i => R x i - C i) := by
  intro x y h
  apply hR
  funext i
  have hi := congrFun h i
  change R x i - C i = R y i - C i at hi
  linarith

/-- A common smooth correction preserves the reference wavefront set. -/
theorem coherent_wavefront {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    (u v : TemperedDistribution X ℂ) (K : X → ℂ)
    (hK : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) K)
    (h : FHTN3Wavefront.SmoothDifference u v K) (H : Set (X × X))
    (hv : FHTN3Wavefront.wavefront v = H) : FHTN3Wavefront.wavefront u = H :=
  (FHTN3Wavefront.wavefront_smooth_transfer u v K hK h).trans hv

/-- A common fixed geometry and trace leave at most a radiation constant. -/
theorem trace_anchor (a R Q da dR dQ A : ℝ → ℝ) (ha : ∀ t, a t ≠ 0)
    (hA : ∀ t, HasDerivAt a (da t) t) (hR : ∀ t, HasDerivAt R (dR t) t)
    (hQ : ∀ t, HasDerivAt Q (dQ t) t)
    (hr : ∀ t, dR t+(da t/a t)*(4*R t+A t)=0)
    (hq : ∀ t, dQ t+(da t/a t)*(4*Q t+A t)=0)
    (t u : ℝ) : a t ^ 4 * (R t-Q t) = a u ^ 4 * (R u-Q u) := by
  obtain ⟨C,hC⟩ := FHTN38Ward.same_trace_radiation a R Q da dR dQ A ha hA hR hQ hr hq
  rw [hC t, hC u]
  field_simp [ha t, ha u]

/-- Equal geometry with a recoverable source excludes any distinct source labels. -/
theorem geometry_source_separation {X G S : Type*} (R : X → G) (B : X → S)
    (L : G → S) (h : ∀ x, L (R x) = B x) (hi : Function.Injective B) :
    Function.Injective R := by
  intro x y he
  apply hi
  exact (h x).symm.trans ((congrArg L he).trans (h y))

/-- Explicit finite interpolation on distinct spatial or momentum labels. -/
theorem cardinal_observation {I : Type*} [Fintype I] [DecidableEq I]
    (k : I → ℝ) (hk : Function.Injective k) (i j : I) :
    (∏ l ∈ Finset.univ.erase i, (k j - k l)/(k i - k l)) =
      if i = j then 1 else 0 := by
  classical
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl]
    apply Finset.prod_eq_one
    intro l hl
    exact div_self (sub_ne_zero.mpr (fun he => (Finset.mem_erase.mp hl).1 (hk he).symm))
  · rw [ite_eq_right h]
    apply Finset.prod_eq_zero (i := j)
    · simp [Ne.symm h]
    · simp

/-- Interpolation separates finite signed shell weights by polynomial tests.
    These tests are not yet identified with stress-energy histories. -/
theorem shell_test_injective {I : Type*} [Fintype I] [DecidableEq I]
    (k : I → ℝ) (hk : Function.Injective k) :
    Function.Injective (fun w : I → ℝ => fun i : I =>
      ∑ j, w j * (∏ l ∈ Finset.univ.erase i, (k j-k l)/(k i-k l))) := by
  intro w z he
  funext i
  have h := congrFun he i
  simpa [cardinal_observation k hk] using h

end QBIR10

#print axioms QBIR10.translation_kernel
#print axioms QBIR10.radial_kernel
#print axioms QBIR10.scale_response
#print axioms QBIR10.counterterm_response
#print axioms QBIR10.coherent_wavefront
#print axioms QBIR10.trace_anchor
#print axioms QBIR10.geometry_source_separation
#print axioms QBIR10.cardinal_observation
#print axioms QBIR10.shell_test_injective

namespace FHTN48Conformal
open FHTN38Ward

def residual (a v E : ℝ → ℝ) (K Λ g : ℝ) (t : ℝ) : ℝ :=
  3*((v t)^2+K*(a t)^2)-Λ*(a t)^4-g*E t

def force (a S : ℝ → ℝ) (K Λ g m : ℝ) (t : ℝ) : ℝ :=
  -K*a t+(2*Λ/3)*(a t)^3+g*m*S t/6

theorem residual_derivative (a v E S : ℝ → ℝ) (K Λ g m t w : ℝ)
    (ha : HasDerivAt a (v t) t) (hv : HasDerivAt v w t)
    (hE : HasDerivAt E (m*v t*S t) t) :
    HasDerivAt (residual a v E K Λ g)
      (6*v t*(w-force a S K Λ g m t)) t := by
  have h := (((hv.pow 2).add ((ha.pow 2).const_mul K)).const_mul 3).sub
    ((ha.pow 4).const_mul Λ)
  have hd := h.sub (hE.const_mul g)
  change HasDerivAt (fun u => 3*((v u)^2+K*(a u)^2)-Λ*(a u)^4-g*E u) _ t
  apply hd.congr_deriv
  unfold force
  ring

theorem residual_constant (a v E S : ℝ → ℝ) (K Λ g m : ℝ)
    (ha : ∀ t, HasDerivAt a (v t) t)
    (hv : ∀ t, HasDerivAt v (force a S K Λ g m t) t)
    (hE : ∀ t, HasDerivAt E (m*v t*S t) t) (t s : ℝ) :
    residual a v E K Λ g t = residual a v E K Λ g s := by
  have h (u : ℝ) : HasDerivAt (residual a v E K Λ g) 0 u := by
    simpa using residual_derivative a v E S K Λ g m u _ (ha u) (hv u) (hE u)
  exact is_const_of_deriv_eq_zero (fun u => (h u).differentiableAt) (fun u => (h u).deriv) t s

theorem constraint_propagates (a v E S : ℝ → ℝ) (K Λ g m : ℝ)
    (ha : ∀ t, HasDerivAt a (v t) t)
    (hv : ∀ t, HasDerivAt v (force a S K Λ g m t) t)
    (hE : ∀ t, HasDerivAt E (m*v t*S t) t) (s : ℝ)
    (hs : residual a v E K Λ g s = 0) :
    ∀ t, residual a v E K Λ g t = 0 :=
  fun t => (residual_constant a v E S K Λ g m ha hv hE t s).trans hs

end FHTN48Conformal
#print axioms FHTN48Conformal.residual_derivative
#print axioms FHTN48Conformal.residual_constant
#print axioms FHTN48Conformal.constraint_propagates

namespace QBISeriesWard
open MeasureTheory Filter
theorem dominated_series_ward (E S : ℕ → ℝ → ℝ) (b : ℝ → ℝ)
    (e d : ℕ → ℝ) (he : Summable e) (hd : Summable d)
    (hE : ∀ j t, ‖E j t‖ ≤ e j) (hS : ∀ j t, ‖S j t‖ ≤ d j)
    (L : ℝ) (hL : 0 ≤ L) (hb : ∀ t, ‖b t‖ ≤ L)
    (hw : ∀ j t, HasDerivAt (E j) (b t*S j t) t) (t : ℝ) :
    HasDerivAt (fun u => ∑' j, E j u) (b t*(∑' j, S j t)) t := by
  have en : ∀ j, 0 ≤ e j := fun j => (norm_nonneg (E j t)).trans (hE j t)
  have dn : ∀ j, 0 ≤ d j := fun j => (norm_nonneg (S j t)).trans (hS j t)
  have ei : Integrable e Measure.count := integrable_count_iff.mpr (by simpa only [Real.norm_eq_abs, abs_of_nonneg (en _)] using he)
  have di : Integrable d Measure.count := integrable_count_iff.mpr (by simpa only [Real.norm_eq_abs, abs_of_nonneg (dn _)] using hd)
  have em (u : ℝ) : Integrable (fun j => E j u) Measure.count :=
    ei.mono' (measurable_of_countable _).aestronglyMeasurable (Eventually.of_forall (fun j => hE j u))
  have sm (u : ℝ) : Integrable (fun j => S j u) Measure.count :=
    di.mono' (measurable_of_countable _).aestronglyMeasurable (Eventually.of_forall (fun j => hS j u))
  have hbound (j : ℕ) (u : ℝ) : ‖b u*S j u‖ ≤ L*d j := by
    rw [norm_mul]
    exact mul_le_mul (hb u) (hS j u) (norm_nonneg _) hL
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜:=ℝ)
    (μ:=Measure.count) (F:=fun u j => E j u) (F':=fun u j => b u*S j u)
    (x₀:=t) (bound:=fun j => L*d j)
    (Metric.ball_mem_nhds t (by norm_num : (0:ℝ)<1))
    (Eventually.of_forall (fun _ => (measurable_of_countable _).aestronglyMeasurable))
    (em t) (measurable_of_countable _).aestronglyMeasurable
    (Eventually.of_forall (fun j u _ => hbound j u)) (di.const_mul L)
    (Eventually.of_forall (fun j u _ => hw j u))).2
  have hs : (∫ j, S j t ∂Measure.count) = ∑' j, S j t := by
    rw [integral_countable (sm t)]
    simp [measureReal_def]
  rw [integral_const_mul, hs] at h
  have hf : (fun u => ∫ j, E j u ∂Measure.count) = (fun u => ∑' j, E j u) := by
    funext u
    rw [integral_countable (em u)]
    simp [measureReal_def]
  rw [hf] at h
  exact h

end QBISeriesWard
#print axioms QBISeriesWard.dominated_series_ward

namespace QBIR11
open scoped BigOperators

/-- All power moments separate finite signed weights, without postulating
    independent observation functions. -/
theorem moment_product_zero {I : Type*} [Fintype I] [DecidableEq I]
    (k w : I → ℝ) (h : ∀ n : ℕ, ∑ j, w j * k j ^ n = 0)
    (S : Finset I) (n : ℕ) :
    ∑ j, w j * k j ^ n * (∏ l ∈ S, (k j - k l)) = 0 := by
  induction S using Finset.induction_on generalizing n with
  | empty => simpa using h n
  | @insert a S ha ih =>
    simp only [Finset.prod_insert ha]
    calc
      _ = (∑ j, w j * k j ^ (n+1) * (∏ l ∈ S, (k j-k l))) -
          k a * (∑ j, w j * k j ^ n * (∏ l ∈ S, (k j-k l))) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _
        rw [pow_succ]
        ring
      _ = 0 := by rw [ih (n+1), ih n]; ring

/-- A nonzero weight at a distinct label is detected by power moments. -/
theorem moments_separate {I : Type*} [Fintype I] [DecidableEq I]
    (k w : I → ℝ) (hk : Function.Injective k)
    (h : ∀ n : ℕ, ∑ j, w j * k j ^ n = 0) (i : I) : w i = 0 := by
  have hz := moment_product_zero k w h (Finset.univ.erase i) 0
  simp only [pow_zero, mul_one] at hz
  have hs : (∑ j, w j * (∏ l ∈ Finset.univ.erase i, (k j-k l))) =
      w i * (∏ l ∈ Finset.univ.erase i, (k i-k l)) := by
    apply Finset.sum_eq_single i
    · intro j _ hj
      have hp : (∏ l ∈ Finset.univ.erase i, (k j-k l)) = 0 := by
        apply Finset.prod_eq_zero (i := j)
        · simp [hj]
        · simp
      rw [hp, mul_zero]
    · simp
  rw [hs] at hz
  have hp : (∏ l ∈ Finset.univ.erase i, (k i-k l)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro l hl
    exact sub_ne_zero.mpr (fun he => (Finset.mem_erase.mp hl).1 (hk he).symm)
  exact (mul_eq_zero.mp hz).resolve_right hp

/-- The moment map is injective for arbitrary finite sets of distinct labels. -/
theorem moment_map_injective {I : Type*} [Fintype I] [DecidableEq I]
    (k : I → ℝ) (hk : Function.Injective k) :
    Function.Injective (fun w : I → ℝ => fun n : ℕ => ∑ j, w j * k j ^ n) := by
  intro w z he
  funext i
  have h : ∀ n : ℕ, ∑ j, (w j-z j) * k j ^ n = 0 := by
    intro n
    have hn := congrFun he n
    change (∑ j, w j * k j ^ n) = (∑ j, z j * k j ^ n) at hn
    simp only [sub_mul, Finset.sum_sub_distrib, hn, sub_self]
  exact sub_eq_zero.mp (moments_separate k (fun j => w j-z j) hk h i)

/-- A massive scalar mode on a static background: energy is constant. -/
theorem oscillator_energy (q p : ℝ → ℝ) (K t : ℝ)
    (hq : HasDerivAt q (p t) t) (hp : HasDerivAt p (-K*q t) t) :
    HasDerivAt (fun u => (p u)^2 + K*(q u)^2) 0 t := by
  convert (hp.pow 2).add ((hq.pow 2).const_mul K) using 1; ring

/-- The squared mode amplitude obeys a third-order differential identity.
    The derivative of 2(p²-Kq²) is -4K times the derivative of q². -/
theorem oscillator_square_third (q p : ℝ → ℝ) (K t : ℝ)
    (hq : HasDerivAt q (p t) t) (hp : HasDerivAt p (-K*q t) t) :
    HasDerivAt (fun u => 2*((p u)^2-K*(q u)^2)) (-4*K*(2*q t*p t)) t := by
  convert ((hp.pow 2).sub ((hq.pow 2).const_mul K)).const_mul 2 using 1; ring

theorem oscillator_square_first (q p : ℝ → ℝ) (t : ℝ)
    (hq : HasDerivAt q (p t) t) : HasDerivAt (fun u => (q u)^2) (2*q t*p t) t := by
  convert hq.pow 2 using 1; ring

theorem oscillator_square_second (q p : ℝ → ℝ) (K t : ℝ)
    (hq : HasDerivAt q (p t) t) (hp : HasDerivAt p (-K*q t) t) :
    HasDerivAt (fun u => 2*q u*p u) (2*((p t)^2-K*(q t)^2)) t := by
  convert (hq.mul hp).const_mul 2 using 1
  · funext u
    change 2 * q u * p u = 2 * (q u * p u)
    ring
  · ring

/-- Even derivative data of the squared modes, once their recurrence is
    established, determine the power moments. -/
theorem jet_recurrence (J : ℕ → ℝ) (k c : ℝ)
    (h0 : J 0 = c) (h : ∀ n, J (n+1) = k * J n) :
    ∀ n, J n = c * k^n := by
  intro n
  induction n with
  | zero => simpa using h0
  | succ n ih => rw [h, ih, pow_succ]; ring

/-- Nonzero initial jet factors and distinct recurrence labels imply
    injectivity of the entire jet response. -/
theorem jet_response_injective {I : Type*} [Fintype I] [DecidableEq I]
    (J : I → ℕ → ℝ) (k c : I → ℝ) (hk : Function.Injective k)
    (hc : ∀ i, c i ≠ 0) (h0 : ∀ i, J i 0 = c i)
    (h : ∀ i n, J i (n+1) = k i * J i n) :
    Function.Injective (fun w : I → ℝ => fun n : ℕ => ∑ i, w i * J i n) := by
  intro w z he
  have hj : ∀ i n, J i n = c i * k i ^ n := fun i => jet_recurrence (J i) (k i) (c i) (h0 i) (h i)
  have hm : (fun n : ℕ => ∑ i, (w i*c i)*k i^n) =
      (fun n : ℕ => ∑ i, (z i*c i)*k i^n) := by
    funext n
    have hn := congrFun he n
    simpa only [hj, mul_assoc] using hn
  have hw := moment_map_injective k hk hm
  funext i
  exact mul_right_cancel₀ (hc i) (congrFun hw i)

end QBIR11
#print axioms QBIR11.moment_product_zero
#print axioms QBIR11.moments_separate
#print axioms QBIR11.moment_map_injective
#print axioms QBIR11.oscillator_energy
#print axioms QBIR11.oscillator_square_third
#print axioms QBIR11.oscillator_square_first
#print axioms QBIR11.oscillator_square_second
#print axioms QBIR11.jet_recurrence
#print axioms QBIR11.jet_response_injective

namespace QBIR12

/-- Time-dependent oscillator energy balance. -/
theorem variable_energy (q p K : ℝ → ℝ) (t d : ℝ)
    (hq : HasDerivAt q (p t) t) (hp : HasDerivAt p (-K t*q t) t)
    (hk : HasDerivAt K d t) :
    HasDerivAt (fun u => (p u)^2 + K u*(q u)^2) (d*(q t)^2) t := by
  convert (hp.pow 2).add (hk.mul (hq.pow 2)) using 1; simp only [Pi.pow_apply]; ring

/-- Damped mode energy balance. -/
theorem damped_energy (q p K : ℝ → ℝ) (t d H : ℝ)
    (hq : HasDerivAt q (p t) t) (hp : HasDerivAt p (-K t*q t-H*p t) t)
    (hk : HasDerivAt K d t) :
    HasDerivAt (fun u => (p u)^2 + K u*(q u)^2)
      (d*(q t)^2-2*H*(p t)^2) t := by
  convert (hp.pow 2).add (hk.mul (hq.pow 2)) using 1; simp only [Pi.pow_apply]; ring

/-- A triangular observation transformation with nonzero diagonal is injective. -/
theorem triangular_transform (A : ℕ → ℕ → ℝ) (x : ℕ → ℝ)
    (hd : ∀ n, A n n ≠ 0)
    (hz : ∀ n, A n n*x n + ∑ j ∈ Finset.range n, A n j*x j = 0) :
    ∀ n, x n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hs : (∑ j ∈ Finset.range n, A n j*x j) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      rw [ih j (Finset.mem_range.mp hj), mul_zero]
    have hn := hz n
    rw [hs, add_zero] at hn
    exact (mul_eq_zero.mp hn).resolve_left (hd n)

/-- Lower-order mixing of moments cannot conceal a nonzero weight. -/
theorem triangular_moments {I : Type*} [Fintype I] [DecidableEq I]
    (k w : I → ℝ) (A : ℕ → ℕ → ℝ) (hk : Function.Injective k)
    (hd : ∀ n, A n n ≠ 0)
    (hz : ∀ n, A n n*(∑ i, w i*k i^n) +
      ∑ j ∈ Finset.range n, A n j*(∑ i, w i*k i^j) = 0) :
    ∀ i, w i = 0 := by
  have hm := triangular_transform A (fun n => ∑ i, w i*k i^n) hd hz
  exact QBIR11.moments_separate k w hk hm

/-- Geometric reconstruction with an injective source map. -/
theorem reconstruction_injective {S G O : Type*} (source : S → O)
    (geometry : S → G) (observe : G → O)
    (hs : Function.Injective source) (h : ∀ s, observe (geometry s) = source s) :
    Function.Injective geometry := by
  intro x y he
  apply hs
  rw [← h x, ← h y, he]

end QBIR12
#print axioms QBIR12.variable_energy
#print axioms QBIR12.damped_energy
#print axioms QBIR12.triangular_transform
#print axioms QBIR12.triangular_moments
#print axioms QBIR12.reconstruction_injective

namespace QBIR13

/-- The third derivative of the squared mode on a variable background. -/
theorem variable_square_third (q p K : ℝ → ℝ) (t d : ℝ)
    (hq : HasDerivAt q (p t) t) (hp : HasDerivAt p (-K t*q t) t)
    (hk : HasDerivAt K d t) :
    HasDerivAt (fun u => 2*((p u)^2-K u*(q u)^2))
      (-4*K t*(2*q t*p t)-2*d*(q t)^2) t := by
  convert ((hp.pow 2).sub (hk.mul (hq.pow 2))).const_mul 2 using 1
  simp only [Pi.pow_apply]
  ring

/-- Energy and squared amplitude determine the squared momentum. -/
theorem momentum_recovery (p q K : ℝ) :
    (p^2+K*q^2)-K*q^2=p^2 := by ring

/-- The variable part of the energy derivative vanishes in the constant-potential case. -/
theorem constant_potential_energy (q p K : ℝ → ℝ) (t : ℝ)
    (hq : HasDerivAt q (p t) t) (hp : HasDerivAt p (-K t*q t) t)
    (hk : HasDerivAt K 0 t) :
    HasDerivAt (fun u => (p u)^2+K u*(q u)^2) 0 t := by
  simpa using QBIR12.variable_energy q p K t 0 hq hp hk

/-- A nonzero common potential derivative permits recovery of amplitude differences. -/
theorem energy_response_separation (d x y : ℝ) (hd : d ≠ 0)
    (h : d*x=d*y) : x=y := mul_left_cancel₀ hd h

/-- Nonzero common multipliers preserve injectivity of an observation family. -/
theorem weighted_observation_injective {S T : Type*} (F : S → T → ℝ)
    (d : T → ℝ) (hd : ∀ t, d t ≠ 0) (hF : Function.Injective F) :
    Function.Injective (fun s t => d t * F s t) := by
  intro x y h
  apply hF
  funext t
  exact mul_left_cancel₀ (hd t) (congrFun h t)

/-- A common state-independent contribution cannot erase differences. -/
theorem common_offset_injective {S T : Type*} (F : S → T → ℝ)
    (b : T → ℝ) (hF : Function.Injective F) :
    Function.Injective (fun s t => F s t + b t) := by
  intro x y h
  apply hF
  funext t
  exact add_right_cancel (congrFun h t)

/-- A vanishing multiplier erases all information at that observation. -/
theorem vanishing_response (d x y : ℝ) (hd : d = 0) : d*x=d*y := by
  simp [hd]

end QBIR13
#print axioms QBIR13.variable_square_third
#print axioms QBIR13.momentum_recovery
#print axioms QBIR13.constant_potential_energy
#print axioms QBIR13.energy_response_separation
#print axioms QBIR13.weighted_observation_injective
#print axioms QBIR13.common_offset_injective
#print axioms QBIR13.vanishing_response


namespace QBIR14

/-- First-order system for quadratic observables, with arbitrary common potential. -/
theorem quadratic_system (q p K : ℝ → ℝ) (t : ℝ)
    (hq : HasDerivAt q (p t) t) (hp : HasDerivAt p (-K t*q t) t) :
    HasDerivAt (fun x => q x*q x) (2*q t*p t) t ∧
    HasDerivAt (fun x => q x*p x) (p t^2-K t*q t^2) t ∧
    HasDerivAt (fun x => p x*p x) (-2*K t*q t*p t) t := by
  constructor
  · convert hq.mul hq using 1 ; ring
  constructor
  · convert hq.mul hp using 1 ; ring
  · convert hp.mul hp using 1 ; ring

/-- The energy channel and the amplitude channel jointly recover momentum. -/
theorem quadratic_channels (u v e K : ℝ) (h : e = v+K*u) : v=e-K*u := by
  rw [h]; ring

/-- A general linear quadratic observable has an explicit derivative. -/
theorem observable_derivative (a b c q p K : ℝ → ℝ) (t A B C : ℝ)
    (ha : HasDerivAt a A t) (hb : HasDerivAt b B t) (hc : HasDerivAt c C t)
    (hq : HasDerivAt q (p t) t) (hp : HasDerivAt p (-K t*q t) t) :
    HasDerivAt (fun x => a x*(q x*q x)+b x*(q x*p x)+c x*(p x*p x))
      ((A-K t*b t)*(q t*q t)+(2*a t+B-2*K t*c t)*(q t*p t)+(b t+C)*(p t*p t)) t := by
  obtain ⟨hu, hv, hw⟩ := quadratic_system q p K t hq hp
  convert ((ha.mul hu).add (hb.mul hv)).add (hc.mul hw) using 1 ; ring

/-- Exact cancellation criterion for a quadratic observation derivative. -/
theorem cancellation_criterion (A B C : ℝ)
    (h : ∀ q p : ℝ, A*q*q+B*q*p+C*p*p=0) : A=0 ∧ B=0 ∧ C=0 := by
  have ha := h 1 0
  have hc := h 0 1
  have hb := h 1 1
  constructor
  · linarith
  constructor <;> linarith

/-- A conserved quadratic observable must satisfy three coefficient equations. -/
theorem conserved_coefficients (a b c A B C K : ℝ)
    (h : ∀ q p : ℝ, (A-K*b)*q*q+(2*a+B-2*K*c)*q*p+(b+C)*p*p=0) :
    A=K*b ∧ B=2*K*c-2*a ∧ C= -b := by
  obtain ⟨h1,h2,h3⟩ := cancellation_criterion _ _ _ h
  constructor
  · linarith
  constructor <;> linarith

/-- Common-background energy differences recover squared amplitudes. -/
theorem energy_difference (d u v : ℝ) (hd : d ≠ 0) (h : d*(u-v)=0) : u=v := by
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hd)

/-- A finite family of weighted amplitudes is separated by its triangular jets. -/
theorem weighted_jet_separation {I : Type*} [Fintype I] [DecidableEq I]
    (k w : I → ℝ) (A : ℕ → ℕ → ℝ) (d : ℕ → ℝ)
    (hk : Function.Injective k) (ha : ∀ n, A n n ≠ 0) (hd : ∀ n, d n ≠ 0)
    (h : ∀ n, d n*(A n n*(∑ i, w i*k i^n)+
      ∑ j ∈ Finset.range n, A n j*(∑ i, w i*k i^j))=0) : ∀ i, w i=0 := by
  apply QBIR12.triangular_moments k w A hk ha
  intro n
  exact (mul_eq_zero.mp (h n)).resolve_left (hd n)

/-- Leading coefficients generated by the even-jet recursion never vanish. -/
theorem leading_nonzero (c : ℕ → ℝ) (h0 : c 0 ≠ 0)
    (h : ∀ n, c (n+1)= -4*c n) : ∀ n, c n ≠ 0 := by
  intro n
  induction n with
  | zero => exact h0
  | succ n ih => rw [h n]; exact mul_ne_zero (by norm_num) ih

/-- Closed form of the leading coefficient recursion. -/
theorem leading_closed (c : ℕ → ℝ) (h : ∀ n, c (n+1)= -4*c n) :
    ∀ n, c n=(-4 : ℝ)^n*c 0 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih => rw [h n, ih, pow_succ]; ring

/-- Polynomial-degree filtration: one recursion step raises the leading degree. -/
theorem leading_step (k c r s : ℝ) (n : ℕ) :
    -4*k*(c*k^n+r)+s=(-4*c)*k^(n+1)+(-4*k*r+s) := by
  rw [pow_succ]; ring

/-- Separation after an arbitrary common additive observation term. -/
theorem offset_weighted_jets {I : Type*} [Fintype I] [DecidableEq I]
    (k w z : I → ℝ) (A : ℕ → ℕ → ℝ) (d b : ℕ → ℝ)
    (hk : Function.Injective k) (ha : ∀ n, A n n ≠ 0) (hd : ∀ n, d n ≠ 0)
    (h : ∀ n, d n*(A n n*(∑ i, (w i-z i)*k i^n)+
      ∑ j ∈ Finset.range n, A n j*(∑ i, (w i-z i)*k i^j))+b n=b n) : w=z := by
  have hz := weighted_jet_separation k (fun i => w i-z i) A d hk ha hd (by
    intro n
    have hn := h n
    linarith)
  funext i
  exact sub_eq_zero.mp (hz i)

/-- A geometric observation that recovers a separating source is itself separating. -/
theorem geometry_source_transfer {S G O : Type*} (g : S → G) (o : G → O)
    (f : S → O) (hf : Function.Injective f) (h : ∀ s, o (g s)=f s) :
    Function.Injective g := QBIR12.reconstruction_injective f g o hf h

/-- In a constant potential the oscillator energy channel loses its time variation. -/
theorem constant_channel (u : ℝ) : (0 : ℝ)*u=0 := by ring

/-- Nonzero curvature coupling is necessary for this particular amplitude channel. -/
theorem channel_necessary (d : ℝ) (h : Function.Injective (fun u : ℝ => d*u)) : d ≠ 0 := by
  intro hz
  have he : (0 : ℝ)=1 := h (by simp [hz])
  norm_num at he

/-- Nonzero curvature coupling is sufficient for this particular amplitude channel. -/
theorem channel_sufficient (d : ℝ) (h : d ≠ 0) : Function.Injective (fun u : ℝ => d*u) := by
  intro x y he
  exact mul_left_cancel₀ h he

end QBIR14

#print axioms QBIR14.quadratic_system
#print axioms QBIR14.quadratic_channels
#print axioms QBIR14.observable_derivative
#print axioms QBIR14.cancellation_criterion
#print axioms QBIR14.conserved_coefficients
#print axioms QBIR14.energy_difference
#print axioms QBIR14.weighted_jet_separation
#print axioms QBIR14.leading_nonzero
#print axioms QBIR14.leading_closed
#print axioms QBIR14.leading_step
#print axioms QBIR14.offset_weighted_jets
#print axioms QBIR14.geometry_source_transfer
#print axioms QBIR14.constant_channel
#print axioms QBIR14.channel_necessary
#print axioms QBIR14.channel_sufficient


namespace QBIR15

/-- The trace channel for a massive conformally coupled scalar is injective
on amplitude differences, once the physical trace identity is supplied. -/
theorem massive_trace_injective (m : ℝ) (hm : m ≠ 0) :
    Function.Injective (fun u : ℝ => -m^2*u) := by
  apply QBIR14.channel_sufficient
  exact neg_ne_zero.mpr (pow_ne_zero 2 hm)

/-- State-independent trace anomaly cancels on a common background. -/
theorem trace_difference (m u v A : ℝ) :
    (-m^2*u+A)-(-m^2*v+A) = -m^2*(u-v) := by ring

/-- Massless conformal trace is blind to the amplitude channel. -/
theorem massless_trace (u A : ℝ) : -(0:ℝ)^2*u+A=A := by ring

/-- The trace and density recover isotropic pressure (signature -+++). -/
theorem pressure_recovery (rho p T : ℝ) (h : T = -rho+3*p) :
    p=(T+rho)/3 := by linarith

/-- Conservation in conformal time expressed through the trace. -/
theorem trace_conservation (rho p T H drho : ℝ)
    (ht : T = -rho+3*p) (hc : drho = -3*H*(rho+p)) :
    drho = -H*(4*rho+T) := by rw [hc, ht]; ring

/-- Algebraic rescaled density identity, the product-rule expression. -/
theorem rescaled_density_balance (a da rho dr T : ℝ)
    (hc : a*dr = -da*(4*rho+T)) :
    4*a^3*da*rho+a^4*dr = -a^3*da*T := by
  linear_combination a^3 * hc

/-- Einstein trace algebra: common curvature fixes common trace. -/
theorem einstein_trace_difference (R L g T U : ℝ) (hg : g ≠ 0)
    (hT : -R+4*L=g*T) (hU : -R+4*L=g*U) : T=U := by
  apply mul_left_cancel₀ hg
  rw [← hT, ← hU]

/-- Conditional transfer from amplitude separation to curvature separation. -/
theorem curvature_trace_injective {S X : Type*} (u : S → X → ℝ)
    (R : S → X → ℝ) (A : X → ℝ) (m g L : ℝ)
    (hm : m ≠ 0) (hg : g ≠ 0) (hu : Function.Injective u)
    (h : ∀ s x, -R s x+4*L=g*(-m^2*u s x+A x)) :
    Function.Injective R := by
  intro s t he
  apply hu
  funext x
  have hs := h s x
  have ht := h t x
  rw [congrFun he x] at hs
  have htr := einstein_trace_difference _ _ _ _ _ hg hs ht
  apply massive_trace_injective m hm
  exact add_right_cancel htr

/-- A common nonzero scale factor preserves pointwise amplitude separation. -/
theorem scale_amplitude_injective {S X : Type*} (u : S → X → ℝ)
    (a : X → ℝ) (ha : ∀ x, a x ≠ 0) (hu : Function.Injective u) :
    Function.Injective (fun s x => (a x)^2*u s x) := by
  exact QBIR13.weighted_observation_injective u _ (fun x => pow_ne_zero 2 (ha x)) hu

/-- Finite shell trace jets retain the full moment rank. -/
theorem massive_shell_separation {I : Type*} [Fintype I] [DecidableEq I]
    (k w : I → ℝ) (A : ℕ → ℕ → ℝ) (m : ℝ)
    (hk : Function.Injective k) (ha : ∀ n, A n n ≠ 0) (hm : m ≠ 0)
    (h : ∀ n, -m^2*(A n n*(∑ i, w i*k i^n)+
      ∑ j ∈ Finset.range n, A n j*(∑ i, w i*k i^j))=0) : ∀ i, w i=0 := by
  exact QBIR14.weighted_jet_separation k w A (fun _ => -m^2) hk ha
    (fun _ => neg_ne_zero.mpr (pow_ne_zero 2 hm)) h

/-- Exact even-jet hierarchy in the constant potential model. -/
theorem constant_even_jets (k : ℝ) (u : ℕ → ℝ)
    (h : ∀ n, u (n+1)= -4*k*u n) : ∀ n, u n=(-4*k)^n*u 0 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih => rw [h n, ih, pow_succ]; ring

/-- General lower triangular recurrence: equality of all jets forces equality
of all moments, including when the coefficients depend on the background. -/
theorem moment_difference_separation {I : Type*} [Fintype I] [DecidableEq I]
    (k w z : I → ℝ) (A : ℕ → ℕ → ℝ)
    (hk : Function.Injective k) (ha : ∀ n, A n n ≠ 0)
    (h : ∀ n, A n n*(∑ i, (w i-z i)*k i^n)+
      ∑ j ∈ Finset.range n, A n j*(∑ i, (w i-z i)*k i^j)=0) : w=z := by
  have hz := QBIR12.triangular_moments k (fun i => w i-z i) A hk ha h
  funext i
  exact sub_eq_zero.mp (hz i)

end QBIR15

#print axioms QBIR15.massive_trace_injective
#print axioms QBIR15.trace_difference
#print axioms QBIR15.massless_trace
#print axioms QBIR15.pressure_recovery
#print axioms QBIR15.trace_conservation
#print axioms QBIR15.rescaled_density_balance
#print axioms QBIR15.einstein_trace_difference
#print axioms QBIR15.curvature_trace_injective
#print axioms QBIR15.scale_amplitude_injective
#print axioms QBIR15.massive_shell_separation
#print axioms QBIR15.constant_even_jets
#print axioms QBIR15.moment_difference_separation


namespace QBIR15Hierarchy

/-- A degree filtration represented by polynomial coefficients. -/
def Lower (n : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ c : ℕ → ℝ, ∀ x, f x = ∑ j ∈ Finset.range n, c j*x^j

 theorem lower_zero (n : ℕ) : Lower n (fun _ => 0) := by
  refine ⟨fun _ => 0, ?_⟩
  intro x
  simp

 theorem lower_add {n : ℕ} {f g : ℝ → ℝ} (hf : Lower n f) (hg : Lower n g) :
    Lower n (fun x => f x+g x) := by
  obtain ⟨c,hc⟩ := hf
  obtain ⟨d,hd⟩ := hg
  refine ⟨fun j => c j+d j, ?_⟩
  intro x
  simp only [hc x, hd x, add_mul, Finset.sum_add_distrib]

 theorem lower_scale {n : ℕ} {f : ℝ → ℝ} (hf : Lower n f) (a : ℝ) :
    Lower n (fun x => a*f x) := by
  obtain ⟨c,hc⟩ := hf
  refine ⟨fun j => a*c j, ?_⟩
  intro x
  dsimp only
  rw [hc x, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  ring

 theorem lower_succ {n : ℕ} {f : ℝ → ℝ} (hf : Lower n f) : Lower (n+1) f := by
  obtain ⟨c,hc⟩ := hf
  refine ⟨fun j => if j<n then c j else 0, ?_⟩
  intro x
  rw [hc x, Finset.sum_range_succ]
  simp only [lt_irrefl, ite_false, zero_mul, add_zero]
  apply Finset.sum_congr rfl
  intro j hj
  simp [Finset.mem_range.mp hj]

/-- Multiplication by the spectral parameter raises the filtration by one. -/
 theorem lower_mul_x {n : ℕ} {f : ℝ → ℝ} (hf : Lower n f) :
    Lower (n+1) (fun x => x*f x) := by
  obtain ⟨c,hc⟩ := hf
  refine ⟨fun j => match j with | 0 => 0 | j+1 => c j, ?_⟩
  intro x
  dsimp only
  rw [hc x, Finset.mul_sum, Finset.sum_range_succ']
  simp only [zero_mul, add_zero]
  apply Finset.sum_congr rfl
  intro j hj
  rw [pow_succ]
  ring

/-- A leading term and strictly lower remainder propagate under the recurrence. -/
 theorem hierarchy_step (n : ℕ) (c : ℝ) (r s : ℝ → ℝ)
    (hr : Lower n r) (hs : Lower (n+1) s) :
    ∃ t : ℝ → ℝ, Lower (n+1) t ∧
      ∀ x, -4*x*(c*x^n+r x)+s x=(-4*c)*x^(n+1)+t x := by
  refine ⟨fun x => -4*(x*r x)+s x, lower_add (lower_scale (lower_mul_x hr) (-4)) hs, ?_⟩
  intro x
  rw [pow_succ]
  ring

/-- All orders, not just a fixed list of jets: conditional degree-controlled
recursion implies a nonzero leading coefficient at every order. -/
 theorem hierarchy_all (J S : ℕ → ℝ → ℝ)
    (h0 : ∀ x, J 0 x=1)
    (hs : ∀ n, Lower (n+1) (S n))
    (h : ∀ n x, J (n+1) x= -4*x*J n x+S n x) :
    ∀ n, ∃ r : ℝ → ℝ, Lower n r ∧ ∀ x, J n x=(-4:ℝ)^n*x^n+r x := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun _ => 0, lower_zero 0, ?_⟩
    intro x
    simp [h0 x]
  | succ n ih =>
    obtain ⟨r,hr,he⟩ := ih
    obtain ⟨t,ht,ht'⟩ := hierarchy_step n ((-4:ℝ)^n) r (S n) hr (hs n)
    refine ⟨t,ht, ?_⟩
    intro x
    rw [h n x, he x, ht' x, pow_succ (-4:ℝ) n]
    ring

end QBIR15Hierarchy

#print axioms QBIR15Hierarchy.lower_zero
#print axioms QBIR15Hierarchy.lower_add
#print axioms QBIR15Hierarchy.lower_scale
#print axioms QBIR15Hierarchy.lower_succ
#print axioms QBIR15Hierarchy.lower_mul_x
#print axioms QBIR15Hierarchy.hierarchy_step
#print axioms QBIR15Hierarchy.hierarchy_all

namespace QBIR16
open QBIR15Hierarchy

 theorem lower_mono {n m : ℕ} {f : ℝ → ℝ} (h : Lower n f) (hm : n ≤ m) : Lower m f := by
  induction m with
  | zero =>
    have e : n = 0 := by omega
    subst n
    exact h
  | succ m ih =>
    by_cases hn : n ≤ m
    · exact lower_succ (ih hn)
    · have e : n = m+1 := by omega
      subst n
      exact h

 theorem lower_const (a : ℝ) : Lower 1 (fun _ => a) := by
  refine ⟨fun _ => a, ?_⟩
  intro x
  simp

 theorem lower_sum {I : Type*} (s : Finset I) (n : ℕ) (f : I → ℝ → ℝ)
    (h : ∀ i ∈ s, Lower n (f i)) : Lower n (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using lower_zero n
  | @insert i s hi ih =>
    have ha := h i (Finset.mem_insert_self i s)
    have hb := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    simpa only [Finset.sum_insert hi] using lower_add ha hb

 def correction (V : ℕ → ℝ) (U : ℕ → ℝ → ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  (∑ l ∈ Finset.range (j+1), (-4 * (Nat.choose j l : ℝ) * V l) * U (j-l+1) x) +
  (∑ l ∈ Finset.range (j+1), (-2 * (Nat.choose j l : ℝ) * V (l+1)) * U (j-l) x)

 theorem correction_bound (V : ℕ → ℝ) (U : ℕ → ℝ → ℝ) (j : ℕ)
    (h : ∀ i ≤ j+1, Lower (i/2+1) (U i)) :
    Lower ((j+1)/2+1) (correction V U j) := by
  apply lower_add
  · apply lower_sum
    intro l hl
    have hb : j-l+1 ≤ j+1 := by omega
    exact lower_scale (lower_mono (h _ hb) (by omega)) _
  · apply lower_sum
    intro l hl
    have hb : j-l ≤ j+1 := by omega
    exact lower_scale (lower_mono (h _ hb) (by omega)) _

 theorem jet_degree (V : ℕ → ℝ) (U : ℕ → ℝ → ℝ)
    (h0 : Lower 1 (U 0)) (h1 : Lower 1 (U 1)) (h2 : Lower 2 (U 2))
    (hr : ∀ j x, U (j+3) x = -4*(x*U (j+1) x)+correction V U j x) :
    ∀ m, Lower (m/2+1) (U m) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | m
    · exact h0
    rcases m with _ | m
    · exact h1
    rcases m with _ | j
    · exact h2
    have hc := correction_bound V U j (fun i hi => ih i (by omega))
    have hu := lower_scale (lower_mul_x (ih (j+1) (by omega))) (-4)
    have he : (j+1)/2+1+1 = (j+3)/2+1 := by omega
    have ht := lower_add hu (lower_mono hc (by omega : (j+1)/2+1 ≤ (j+1)/2+1+1))
    rw [he] at ht
    have hf : U (j+3) = (fun x => -4*(x*U (j+1) x)+correction V U j x) := by
      funext x
      exact hr j x
    rw [hf]
    exact ht

 theorem even_leading (V : ℕ → ℝ) (U : ℕ → ℝ → ℝ)
    (h0 : Lower 1 (U 0)) (h1 : Lower 1 (U 1)) (h2 : Lower 2 (U 2))
    (hb : ∀ x, U 2 x = -2*x-2*V 0)
    (hr : ∀ j x, U (j+3) x = -4*(x*U (j+1) x)+correction V U j x) :
    ∀ n, ∃ r : ℝ → ℝ, Lower (n+1) r ∧
      ∀ x, U (2*n+2) x = (-2)*(-4:ℝ)^n*x^(n+1)+r x := by
  have hd := jet_degree V U h0 h1 h2 hr
  intro n
  induction n with
  | zero =>
    refine ⟨fun _ => -2*V 0, lower_const _, ?_⟩
    intro x
    rw [show 2*0+2 = 2 by decide, hb x]; simp; ring
  | succ n ih =>
    obtain ⟨r, hl, he⟩ := ih
    have hc := correction_bound V U (2*n+1) (fun i _ => hd i)
    have hc' : Lower (n+2) (correction V U (2*n+1)) := by
      convert hc using 1; omega
    obtain ⟨t, ht, ht'⟩ := hierarchy_step (n+1) ((-2)*(-4:ℝ)^n) r _ hl hc'
    refine ⟨t, ht, ?_⟩
    intro x
    have e : 2*(n+1)+2 = (2*n+1)+3 := by omega
    rw [e, hr, show 2*n+1+1 = 2*n+2 by omega, he x]
    calc
      _ = -4*x*((-2)*(-4:ℝ)^n*x^(n+1)+r x)+correction V U (2*n+1) x := by ring
      _ = _ := by rw [ht', pow_succ (-4:ℝ) n]; ring

end QBIR16
#print axioms QBIR16.lower_mono
#print axioms QBIR16.lower_const
#print axioms QBIR16.lower_sum
#print axioms QBIR16.correction_bound
#print axioms QBIR16.jet_degree
#print axioms QBIR16.even_leading

namespace QBIR17
open QBIR15Hierarchy QBIR16

/-- Continuous derivative towers, not merely numerical jet sequences. -/
def Tower (F : ℕ → ℝ → ℝ) : Prop :=
  ∀ n t, HasDerivAt (F n) (F (n+1) t) t

theorem tower_deriv (F : ℕ → ℝ → ℝ) (h : Tower F) (n : ℕ) :
    deriv (F n) = F (n+1) := by
  funext t
  exact (h n t).deriv

theorem tower_iterated (F : ℕ → ℝ → ℝ) (h : Tower F) (n : ℕ) :
    iteratedDeriv n (F 0) = F n := by
  induction n with
  | zero => simp
  | succ n ih => rw [iteratedDeriv_succ, ih, tower_deriv F h]

theorem tower_unique (F G : ℕ → ℝ → ℝ) (hf : Tower F) (hg : Tower G)
    (h : F 0 = G 0) : F = G := by
  funext n
  rw [← tower_iterated F hf n, ← tower_iterated G hg n, h]

/-- Differentiate the squared mode equation at every time, not only at zero. -/
theorem square_tower_equation (q p V : ℝ → ℝ) (x : ℝ)
    (U W : ℕ → ℝ → ℝ) (hu : Tower U) (hw : Tower W)
    (hU : U 0 = fun t => (q t)^2) (hV : W 0 = V)
    (hq : ∀ t, HasDerivAt q (p t) t)
    (hp : ∀ t, HasDerivAt p (-(x+V t)*q t) t) :
    ∀ t, U 3 t = -4*(x+V t)*U 1 t-2*W 1 t*U 0 t := by
  have h1 : U 1 = fun t => 2*q t*p t := by
    funext t
    have hh := hu 0 t
    rw [hU] at hh
    exact hh.unique (QBIR11.oscillator_square_first q p t (hq t))
  have h2 : U 2 = fun t => 2*((p t)^2-(x+V t)*(q t)^2) := by
    funext t
    have hh := hu 1 t
    rw [h1] at hh
    exact hh.unique (QBIR11.oscillator_square_second q p (x+V t) t (hq t) (hp t))
  intro t
  have hv := hw 0 t
  rw [hV] at hv
  have hk : HasDerivAt (fun s => x+V s) (W 1 t) t := hv.const_add x
  have hh := hu 2 t
  rw [h2] at hh
  rw [h1, hU]
  exact hh.unique (QBIR13.variable_square_third q p (fun s => x+V s) t (W 1 t) (hq t) (hp t) hk)

/-- Product rule at arbitrary order using Mathlib's smooth Leibniz theorem. -/
theorem smooth_product_jet (f g : ℝ → ℝ) (hf : ContDiff ℝ ⊤ f)
    (hg : ContDiff ℝ ⊤ g) (n : ℕ) (t : ℝ) :
    iteratedDeriv n (fun s => f s*g s) t =
      ∑ l ∈ Finset.range (n+1), (Nat.choose n l : ℝ)*iteratedDeriv l f t*iteratedDeriv (n-l) g t := by
  have hf' : ContDiffAt ℝ (n : WithTop ℕ∞) f t :=
    (hf.of_le le_top).contDiffAt
  have hg' : ContDiffAt ℝ (n : WithTop ℕ∞) g t :=
    (hg.of_le le_top).contDiffAt
  exact iteratedDeriv_fun_mul hf' hg'

/-- Algebraic transfer of all polynomial observations to power moments. -/
theorem lower_moment_zero {I : Type*} [Fintype I] (k w : I → ℝ)
    (n : ℕ) (f : ℝ → ℝ) (hf : Lower n f)
    (hm : ∀ j < n, ∑ i, w i*k i^j = 0) : ∑ i, w i*f (k i) = 0 := by
  obtain ⟨c,hc⟩ := hf
  simp only [hc, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j hj
  calc
    _ = c j * ∑ i, w i*k i^j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = 0 := by rw [hm j (Finset.mem_range.mp hj), mul_zero]

/-- Arbitrarily many distinct spectral labels are separated by the even jets. -/
theorem even_jets_separate {I : Type*} [Fintype I] [DecidableEq I]
    (k : I → ℝ) (hk : Function.Injective k) (V : ℕ → ℝ) (U : ℕ → ℝ → ℝ)
    (h0 : ∀ x, U 0 x = 1) (h1 : Lower 1 (U 1)) (h2 : Lower 2 (U 2))
    (hb : ∀ x, U 2 x = -2*x-2*V 0)
    (hr : ∀ j x, U (j+3) x = -4*(x*U (j+1) x)+correction V U j x) :
    Function.Injective (fun w : I → ℝ => fun n : ℕ => ∑ i, w i*U (2*n) (k i)) := by
  intro w z he
  let d : I → ℝ := fun i => w i-z i
  have hz : ∀ n : ℕ, ∑ i, d i*U (2*n) (k i) = 0 := by
    intro n
    have hh := congrFun he n
    change (∑ i, w i*U (2*n) (k i)) = (∑ i, z i*U (2*n) (k i)) at hh
    simp only [d, sub_mul, Finset.sum_sub_distrib, hh, sub_self]
  have h0' : Lower 1 (U 0) := by
    have e : U 0 = fun _ => 1 := funext h0
    rw [e]
    exact lower_const 1
  have hm : ∀ n : ℕ, ∑ i, d i*k i^n = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      cases n with
      | zero => simpa [h0] using hz 0
      | succ n =>
        obtain ⟨r,hl,he'⟩ := even_leading V U h0' h1 h2 hb hr n
        have hlow := lower_moment_zero k d (n+1) r hl ih
        have hh := hz (n+1)
        rw [show 2*(n+1)=2*n+2 by omega] at hh
        simp only [he', mul_add, Finset.sum_add_distrib, hlow, add_zero] at hh
        have hh' : ((-2)*(-4:ℝ)^n)*(∑ i, d i*k i^(n+1)) = 0 := by
          rw [Finset.mul_sum]
          calc
            _ = ∑ i, d i*((-2)*(-4:ℝ)^n*k i^(n+1)) := by
              apply Finset.sum_congr rfl
              intro i hi
              ring
            _ = 0 := hh
        exact (mul_eq_zero.mp hh').resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num)))
  funext i
  exact sub_eq_zero.mp (QBIR11.moments_separate k d hk hm i)

end QBIR17
#print axioms QBIR17.tower_deriv
#print axioms QBIR17.tower_iterated
#print axioms QBIR17.tower_unique
#print axioms QBIR17.square_tower_equation
#print axioms QBIR17.smooth_product_jet
#print axioms QBIR17.lower_moment_zero
#print axioms QBIR17.even_jets_separate

namespace QBIR18
open QBIR15Hierarchy QBIR16 QBIR17

 theorem tower_shift (F : ℕ → ℝ → ℝ) (h : Tower F) (a n : ℕ) :
    iteratedDeriv n (F a) = F (a+n) := by
  have hs : Tower (fun j => F (a+j)) := by
    intro j t
    simpa only [Nat.add_assoc] using h (a+j) t
  simpa using tower_iterated (fun j => F (a+j)) hs n

 theorem tower_product (F G : ℕ → ℝ → ℝ) (hf : Tower F) (hg : Tower G)
    (sf : ContDiff ℝ ⊤ (F 0)) (sg : ContDiff ℝ ⊤ (G 0)) (n : ℕ) (t : ℝ) :
    iteratedDeriv n (fun s => F 0 s * G 0 s) t =
      ∑ l ∈ Finset.range (n+1), (Nat.choose n l : ℝ)*F l t*G (n-l) t := by
  simpa only [tower_iterated F hf, tower_iterated G hg] using
    smooth_product_jet (F 0) (G 0) sf sg n t

 theorem continuous_recurrence (x : ℝ) (U W : ℕ → ℝ → ℝ)
    (hu : Tower U) (hw : Tower W)
    (su : ∀ j, ContDiff ℝ ⊤ (U j)) (sw : ∀ j, ContDiff ℝ ⊤ (W j))
    (he : ∀ t, U 3 t = -4*(x+W 0 t)*U 1 t-2*W 1 t*U 0 t)
    (n : ℕ) (t : ℝ) :
    U (n+3) t = -4*(x*U (n+1) t) +
      correction (fun j => W j t) (fun j (_ : ℝ) => U j t) n x := by
  let A : ℝ → ℝ := fun s => W 0 s * U 1 s
  let B : ℝ → ℝ := fun s => W 1 s * U 0 s
  have sa : ContDiff ℝ ⊤ A := (sw 0).mul (su 1)
  have sb : ContDiff ℝ ⊤ B := (sw 1).mul (su 0)
  have sc : ContDiff ℝ ⊤ (fun s => (-4*x)*U 1 s) := contDiff_const.mul (su 1)
  have sd : ContDiff ℝ ⊤ (fun s => (-4:ℝ)*A s) := contDiff_const.mul sa
  have se : ContDiff ℝ ⊤ (fun s => (-2:ℝ)*B s) := contDiff_const.mul sb
  have e : U 3 = fun s => ((-4*x)*U 1 s + (-4)*A s) + (-2)*B s := by
    funext s
    rw [he s]
    dsimp [A,B]
    ring
  have h := congrFun (tower_shift U hu 3 n) t
  rw [e] at h
  have add_rule (f g : ℝ → ℝ) (hf : ContDiff ℝ ⊤ f) (hg : ContDiff ℝ ⊤ g) :
      iteratedDeriv n (fun s => f s+g s) t = iteratedDeriv n f t + iteratedDeriv n g t :=
    iteratedDeriv_fun_add (hf.of_le le_top).contDiffAt (hg.of_le le_top).contDiffAt
  have scale_rule (c : ℝ) (f : ℝ → ℝ) (hf : ContDiff ℝ ⊤ f) :
      iteratedDeriv n (fun s => c*f s) t = c*iteratedDeriv n f t := by
    exact iteratedDeriv_const_mul c (hf.of_le le_top).contDiffAt
  rw [add_rule _ _ (sc.add sd) se, add_rule _ _ sc sd,
    scale_rule _ _ (su 1), scale_rule _ _ sa, scale_rule _ _ sb] at h
  have ha : iteratedDeriv n A t = ∑ l ∈ Finset.range (n+1),
      (Nat.choose n l : ℝ)*W l t*U (n-l+1) t := by
    dsimp [A]
    rw [smooth_product_jet _ _ (sw 0) (su 1)]
    simp only [tower_iterated W hw, tower_shift U hu 1, Nat.add_comm 1]
  have hb : iteratedDeriv n B t = ∑ l ∈ Finset.range (n+1),
      (Nat.choose n l : ℝ)*W (l+1) t*U (n-l) t := by
    dsimp [B]
    rw [smooth_product_jet _ _ (sw 1) (su 0)]
    simp only [tower_iterated U hu, tower_shift W hw 1, Nat.add_comm 1]
  rw [ha, hb, tower_shift U hu 1] at h
  rw [Nat.add_comm 3 n] at h
  rw [← h]
  unfold correction
  simp only [Finset.mul_sum]
  have hA : (∑ l ∈ Finset.range (n+1), (-4:ℝ)*((Nat.choose n l : ℝ)*W l t*U (n-l+1) t)) =
      ∑ l ∈ Finset.range (n+1), (-4*(Nat.choose n l : ℝ)*W l t)*U (n-l+1) t := by
    apply Finset.sum_congr rfl
    intro l hl
    ring
  have hB : (∑ l ∈ Finset.range (n+1), (-2:ℝ)*((Nat.choose n l : ℝ)*W (l+1) t*U (n-l) t)) =
      ∑ l ∈ Finset.range (n+1), (-2*(Nat.choose n l : ℝ)*W (l+1) t)*U (n-l) t := by
    apply Finset.sum_congr rfl
    intro l hl
    ring
  rw [Nat.add_comm 1 n, hA,hB]
  ring

 theorem continuous_even_separation {I : Type*} [Fintype I] [DecidableEq I]
    (k : I → ℝ) (hk : Function.Injective k)
    (U : ℝ → ℕ → ℝ → ℝ) (W : ℕ → ℝ → ℝ)
    (hu : ∀ x, Tower (U x)) (hw : Tower W)
    (su : ∀ x j, ContDiff ℝ ⊤ (U x j)) (sw : ∀ j, ContDiff ℝ ⊤ (W j))
    (he : ∀ x t, U x 3 t = -4*(x+W 0 t)*U x 1 t-2*W 1 t*U x 0 t)
    (h0 : ∀ x, U x 0 0 = 1) (h1 : ∀ x, U x 1 0 = 0)
    (h2 : ∀ x, U x 2 0 = -2*x-2*W 0 0) :
    Function.Injective (fun w : I → ℝ => fun n : ℕ => ∑ i, w i*U (k i) (2*n) 0) := by
  let J : ℕ → ℝ → ℝ := fun j x => U x j 0
  have hj1 : Lower 1 (J 1) := by
    have e : J 1 = fun _ => 0 := funext h1
    rw [e]
    exact lower_const 0
  have hj2 : Lower 2 (J 2) := by
    refine ⟨fun j => if j = 0 then -2*W 0 0 else -2, ?_⟩
    intro x
    change U x 2 0 = _
    rw [h2 x]
    simp [Finset.sum_range_succ]
    ring
  have hr : ∀ j x, J (j+3) x = -4*(x*J (j+1) x)+correction (fun l => W l 0) J j x := by
    intro j x
    exact continuous_recurrence x (U x) W (hu x) hw (su x) sw (he x) j 0
  exact even_jets_separate k hk (fun j => W j 0) J h0 hj1 hj2 h2 hr

end QBIR18
#print axioms QBIR18.tower_shift
#print axioms QBIR18.tower_product
#print axioms QBIR18.continuous_recurrence
#print axioms QBIR18.continuous_even_separation

namespace QBIR19

/-- Finite positive covariance additions: positivity on arbitrary real tests. -/
theorem positive_addition {I : Type*} [Fintype I] (w z : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) : 0 ≤ ∑ i, w i * (z i)^2 := by
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)

/-- Real and imaginary components of a complex mode test. -/
theorem positive_complex_components {I : Type*} [Fintype I] (w r s : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) : 0 ≤ ∑ i, w i * ((r i)^2+(s i)^2) := by
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Pairing opposite phases removes dependence on the absolute spatial phase. -/
theorem phase_pair (x y : ℝ) : Real.cos x * Real.cos y + Real.sin x * Real.sin y = Real.cos (x-y) := by
  rw [Real.cos_sub]

 theorem phase_translation (x y h : ℝ) :
    Real.cos ((x+h)-(y+h)) = Real.cos (x-y) := by
  congr 1
  ring

 theorem phase_diagonal (x : ℝ) : Real.cos x ^ 2 + Real.sin x ^ 2 = 1 := by
  nlinarith [Real.sin_sq_add_cos_sq x]

/-- Radial kernel, the spherical average of plane waves is a separate obligation. -/
theorem radial_symmetry (F : ℝ → ℝ) (x y : ℝ) : F (|x-y|) = F (|y-x|) := by
  rw [abs_sub_comm]

 theorem radial_translation (F : ℝ → ℝ) (x y h : ℝ) : F (|(x+h)-(y+h)|) = F (|x-y|) := by
  have e : (x+h)-(y+h)=x-y := by ring
  rw [e]

/-- Positive open coordinate chart around a strictly positive baseline. -/
theorem positive_chart {I : Type*} (w : I → ℝ) (r : ℝ) (_hr : 0 < r)
    (hw : ∀ i, |w i| < r) : ∀ i, 0 < r+w i := by
  intro i
  have h := (abs_lt.mp (hw i)).1
  linarith

 theorem chart_injective {I : Type*} (r : ℝ) : Function.Injective (fun w : I → ℝ => fun i => r+w i) := by
  intro w v h
  funext i
  have e := congrFun h i
  exact add_left_cancel e

/-- The trace multiplier includes the physical inverse scale factor squared. -/
theorem trace_multiplier_nonzero (m a : ℝ) (hm : m ≠ 0) (ha : a ≠ 0) : -m^2/a^2 ≠ 0 := by
  exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hm)) (pow_ne_zero 2 ha)

 theorem physical_trace_cancel (m a A u v : ℝ) (hm : m ≠ 0) (ha : a ≠ 0)
    (h : (-m^2/a^2)*u+A = (-m^2/a^2)*v+A) : u=v := by
  exact mul_left_cancel₀ (trace_multiplier_nonzero m a hm ha) (add_right_cancel h)

/-- Common-background trace separation from the certified continuous jets.
The trace identity and the mode towers are explicit hypotheses. -/
theorem physical_trace_separation {I : Type*} [Fintype I] [DecidableEq I]
    (k : I → ℝ) (hk : Function.Injective k)
    (U : ℝ → ℕ → ℝ → ℝ) (W : ℕ → ℝ → ℝ)
    (hu : ∀ x, QBIR17.Tower (U x)) (hw : QBIR17.Tower W)
    (su : ∀ x j, ContDiff ℝ ⊤ (U x j)) (sw : ∀ j, ContDiff ℝ ⊤ (W j))
    (he : ∀ x t, U x 3 t = -4*(x+W 0 t)*U x 1 t-2*W 1 t*U x 0 t)
    (h0 : ∀ x, U x 0 0 = 1) (h1 : ∀ x, U x 1 0 = 0)
    (h2 : ∀ x, U x 2 0 = -2*x-2*W 0 0)
    (m : ℝ) (hm : m ≠ 0) (a A : ℝ → ℝ) (ha : ∀ t, a t ≠ 0) :
    Function.Injective (fun w : I → ℝ => fun t => (-m^2/(a t)^2)*(∑ i, w i*U (k i) 0 t)+A t) := by
  intro w v h
  have hbase : ∀ t, ∑ i, w i*U (k i) 0 t = ∑ i, v i*U (k i) 0 t := by
    intro t
    exact physical_trace_cancel m (a t) (A t) _ _ hm (ha t) (congrFun h t)
  have hall : ∀ j t, ∑ i, w i*U (k i) j t = ∑ i, v i*U (k i) j t := by
    intro j
    induction j with
    | zero => exact hbase
    | succ j ih =>
      intro t
      have dl : HasDerivAt (fun s => ∑ i, w i*U (k i) j s) (∑ i, w i*U (k i) (j+1) t) t := by
        apply HasDerivAt.fun_sum
        intro i hi
        exact (hu (k i) j t).const_mul (w i)
      have dr : HasDerivAt (fun s => ∑ i, v i*U (k i) j s) (∑ i, v i*U (k i) (j+1) t) t := by
        apply HasDerivAt.fun_sum
        intro i hi
        exact (hu (k i) j t).const_mul (v i)
      have eqf : (fun s => ∑ i, w i*U (k i) j s) = (fun s => ∑ i, v i*U (k i) j s) := funext ih
      rw [eqf] at dl
      exact dl.unique dr
  apply QBIR18.continuous_even_separation k hk U W hu hw su sw he h0 h1 h2
  funext n
  exact hall (2*n) 0

end QBIR19

#print axioms QBIR19.positive_addition
#print axioms QBIR19.positive_complex_components
#print axioms QBIR19.phase_pair
#print axioms QBIR19.phase_translation
#print axioms QBIR19.phase_diagonal
#print axioms QBIR19.radial_symmetry
#print axioms QBIR19.radial_translation
#print axioms QBIR19.positive_chart
#print axioms QBIR19.chart_injective
#print axioms QBIR19.trace_multiplier_nonzero
#print axioms QBIR19.physical_trace_cancel
#print axioms QBIR19.physical_trace_separation

namespace QBIR20

/-- A finite covariance update built from real test functionals. -/
def covariance {I E : Type*} [Fintype I] (w : I → ℝ) (L : I → E → ℝ) (f g : E) : ℝ :=
  ∑ i, w i * L i f * L i g

theorem covariance_symm {I E : Type*} [Fintype I] (w : I → ℝ) (L : I → E → ℝ) (f g : E) :
    covariance w L f g = covariance w L g f := by
  unfold covariance
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem covariance_positive {I E : Type*} [Fintype I] (w : I → ℝ) (L : I → E → ℝ)
    (hw : ∀ i, 0 ≤ w i) (f : E) : 0 ≤ covariance w L f f := by
  unfold covariance
  apply Finset.sum_nonneg
  intro i _
  calc
    0 ≤ w i * (L i f)^2 := mul_nonneg (hw i) (sq_nonneg _)
    _ = w i * L i f * L i f := by ring

theorem covariance_add_weights {I E : Type*} [Fintype I] (w v : I → ℝ) (L : I → E → ℝ) (f g : E) :
    covariance (fun i => w i + v i) L f g = covariance w L f g + covariance v L f g := by
  unfold covariance
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem covariance_field_left {I E : Type*} [Fintype I] (w : I → ℝ) (L : I → E → ℝ)
    (P : E → E) (h : ∀ i f, L i (P f) = 0) (f g : E) : covariance w L (P f) g = 0 := by
  simp [covariance, h]

theorem covariance_field_right {I E : Type*} [Fintype I] (w : I → ℝ) (L : I → E → ℝ)
    (P : E → E) (h : ∀ i f, L i (P f) = 0) (f g : E) : covariance w L f (P g) = 0 := by
  simp [covariance, h]

theorem covariance_preserves_commutator {I E : Type*} [Fintype I] (w : I → ℝ) (L : I → E → ℝ)
    (B : E → E → ℝ) (f g : E) :
    (B f g + covariance w L f g) - (B g f + covariance w L g f) = B f g - B g f := by
  rw [covariance_symm w L f g]
  ring

theorem covariance_preserves_positive {I E : Type*} [Fintype I] (w : I → ℝ) (L : I → E → ℝ)
    (B : E → E → ℝ) (hw : ∀ i, 0 ≤ w i) (hB : ∀ f, 0 ≤ B f f) (f : E) :
    0 ≤ B f f + covariance w L f f := add_nonneg (hB f) (covariance_positive w L hw f)

/-- Abstract complex positivity via real and imaginary test components. -/
theorem complex_update_positive {I : Type*} [Fintype I] (w r s : I → ℝ) (b : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hb : 0 ≤ b) :
    0 ≤ b + ∑ i, w i * ((r i)^2 + (s i)^2) :=
  add_nonneg hb (QBIR19.positive_complex_components w r s hw)

/-- A common geometry determines the same source through its field equation.
    No existence of physical solutions is asserted here. -/
theorem common_geometry_source {S G O : Type*} (a : S → G) (T : G → S → O)
    (E : G → O) (h : ∀ w, T (a w) w = E (a w)) {w v : S} (e : a w = a v) :
    T (a w) w = T (a w) v := by
  calc
    T (a w) w = E (a w) := h w
    _ = E (a v) := congrArg E e
    _ = T (a v) v := (h v).symm
    _ = T (a w) v := by rw [e]

theorem selfconsistent_injective {S G O : Type*} (a : S → G) (T : G → S → O)
    (E : G → O) (h : ∀ w, T (a w) w = E (a w))
    (hsep : ∀ g, Function.Injective (T g)) : Function.Injective a := by
  intro w v e
  exact hsep (a w) (common_geometry_source a T E h e)

/-- Separation only on realized backgrounds suffices. -/
theorem realized_geometry_injective {S G O : Type*} (a : S → G) (T : G → S → O)
    (E : G → O) (h : ∀ w, T (a w) w = E (a w))
    (hsep : ∀ w, Function.Injective (T (a w))) : Function.Injective a := by
  intro w v e
  exact hsep w (common_geometry_source a T E h e)

/-- Existence and uniqueness from uniform contraction, then separation. -/
theorem contraction_family {S G O : Type*} [MetricSpace G] [CompleteSpace G] [Nonempty G]
    (F : S → G → G) (T : G → S → O) (E : G → O) (q : ℝ)
    (hq : 0 ≤ q) (hq1 : q < 1) (hc : ∀ w x y, dist (F w x) (F w y) ≤ q * dist x y)
    (he : ∀ w g, F w g = g → T g w = E g)
    (hs : ∀ g, Function.Injective (T g)) :
    ∃ a : S → G, Function.Injective a ∧ ∀ w, F w (a w) = a w := by
  classical
  have ex : ∀ w, ∃ g, F w g = g := by
    intro w
    obtain ⟨g, hg, _, _⟩ := QBI.contraction_fixed_point (F w) hq hq1 (hc w)
    exact ⟨g, hg⟩
  let a : S → G := fun w => Classical.choose (ex w)
  have ha : ∀ w, F w (a w) = a w := fun w => Classical.choose_spec (ex w)
  exact ⟨a, selfconsistent_injective a T E (fun w => he w (a w) (ha w)) hs, ha⟩

/-- If a geometry factorizes, its parameter map must already separate states. -/
theorem factor_parameter_injective {S G P : Type*} (a : S → G) (p : S → P) (r : P → G)
    (ha : Function.Injective a) (h : ∀ w, a w = r (p w)) : Function.Injective p := by
  intro w v e
  apply ha
  rw [h w, h v, e]

/-- Common-background subtraction removes arbitrary geometry-only terms. -/
theorem geometry_counterterm_cancel {S G : Type*} (T : G → S → ℝ) (C : G → ℝ) (g : G)
    (w v : S) (h : T g w + C g = T g v + C g) : T g w = T g v := add_right_cancel h

end QBIR20

#print axioms QBIR20.covariance_symm
#print axioms QBIR20.covariance_positive
#print axioms QBIR20.covariance_add_weights
#print axioms QBIR20.covariance_field_left
#print axioms QBIR20.covariance_field_right
#print axioms QBIR20.covariance_preserves_commutator
#print axioms QBIR20.covariance_preserves_positive
#print axioms QBIR20.complex_update_positive
#print axioms QBIR20.common_geometry_source
#print axioms QBIR20.selfconsistent_injective
#print axioms QBIR20.realized_geometry_injective
#print axioms QBIR20.contraction_family
#print axioms QBIR20.factor_parameter_injective
#print axioms QBIR20.geometry_counterterm_cancel

namespace QBIR21

/-- Quantitative dependence of fixed points on a change of the map. -/
theorem fixed_point_stability {G : Type*} [MetricSpace G]
    (F H : G → G) (x y : G) (q δ : ℝ) (hq : q < 1)
    (hc : ∀ a b, dist (F a) (F b) ≤ q * dist a b)
    (hx : F x = x) (hy : H y = y) (hd : dist (F y) (H y) ≤ δ) :
    dist x y ≤ δ / (1-q) := by
  have h : dist x y ≤ q * dist x y + δ := calc
    dist x y = dist (F x) (H y) := by rw [hx, hy]
    _ ≤ dist (F x) (F y) + dist (F y) (H y) := dist_triangle _ _ _
    _ ≤ _ := add_le_add (hc x y) hd
  apply (le_div_iff₀ (sub_pos.mpr hq)).2
  linarith

 theorem parameter_stability {S G : Type*} [MetricSpace S] [MetricSpace G]
    (F : S → G → G) (a : S → G) (q L : ℝ) (hq : q < 1)
    (hc : ∀ w x y, dist (F w x) (F w y) ≤ q * dist x y)
    (ha : ∀ w, F w (a w) = a w)
    (hp : ∀ w v x, dist (F w x) (F v x) ≤ L * dist w v) (w v : S) :
    dist (a w) (a v) ≤ (L/(1-q))*dist w v := by
  calc
    _ ≤ (L * dist w v)/(1-q) := fixed_point_stability (F w) (F v) (a w) (a v) q _ hq (hc w) (ha w) (ha v) (hp w v (a v))
    _ = _ := by ring

 theorem parameter_lipschitz {S G : Type*} [MetricSpace S] [MetricSpace G]
    (F : S → G → G) (a : S → G) (q L : ℝ) (hq : q < 1) (hL : 0 ≤ L)
    (hc : ∀ w x y, dist (F w x) (F w y) ≤ q * dist x y)
    (ha : ∀ w, F w (a w) = a w)
    (hp : ∀ w v x, dist (F w x) (F v x) ≤ L * dist w v) :
    LipschitzWith (⟨L/(1-q), div_nonneg hL (sub_nonneg.mpr hq.le)⟩ : NNReal) a := by
  apply LipschitzWith.of_dist_le_mul
  exact parameter_stability F a q L hq hc ha hp

 theorem continuous_injective_family {S G O : Type*} [MetricSpace S] [MetricSpace G]
    [CompleteSpace G] [Nonempty G]
    (F : S → G → G) (T : G → S → O) (E : G → O) (q L : ℝ)
    (hq0 : 0 ≤ q) (hq : q < 1) (hL : 0 ≤ L)
    (hc : ∀ w x y, dist (F w x) (F w y) ≤ q * dist x y)
    (hp : ∀ w v x, dist (F w x) (F v x) ≤ L * dist w v)
    (he : ∀ w g, F w g = g → T g w = E g)
    (hs : ∀ g, Function.Injective (T g)) :
    ∃ a : S → G, Continuous a ∧ Function.Injective a ∧ ∀ w, F w (a w) = a w := by
  obtain ⟨a, hi, ha⟩ := QBIR20.contraction_family F T E q hq0 hq hc he hs
  exact ⟨a, (parameter_lipschitz F a q L hq hL hc ha hp).continuous, hi, ha⟩

/-- An approximate fixed point has a certified residual bound. -/
theorem residual_bound {G : Type*} [MetricSpace G] (F : G → G) (x y : G)
    (q : ℝ) (hq : q < 1) (hc : ∀ a b, dist (F a) (F b) ≤ q * dist a b)
    (hx : F x = x) : dist x y ≤ dist (F y) y / (1-q) := by
  exact fixed_point_stability F id x y q _ hq hc hx rfl (le_refl _)

/-- An affine encoding of an open positive orthant cannot hide a kernel direction. -/
theorem positive_affine_injective {I V : Type*} [Fintype I] [AddCommGroup V] [Module ℝ V]
    (E : (I → ℝ) →ₗ[ℝ] V) (b : V)
    (h : ∀ w v : I → ℝ, (∀ i, 0 < w i) → (∀ i, 0 < v i) →
      E w + b = E v + b → w = v) : Function.Injective E := by
  intro x y he
  let z : I → ℝ := fun i => |x i| + |y i| + 1
  have hx : ∀ i, 0 < (x+z) i := by
    intro i
    change 0 < x i + (|x i| + |y i| + 1)
    linarith [neg_abs_le (x i), abs_nonneg (y i)]
  have hy : ∀ i, 0 < (y+z) i := by
    intro i
    change 0 < y i + (|x i| + |y i| + 1)
    linarith [neg_abs_le (y i), abs_nonneg (x i)]
  have hh : E (x+z) + b = E (y+z) + b := by rw [map_add, map_add, he]
  exact add_right_cancel (h (x+z) (y+z) hx hy hh)

 theorem positive_affine_dimension {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (E : (Fin n → ℝ) →ₗ[ℝ] V) (b : V)
    (h : ∀ w v : Fin n → ℝ, (∀ i, 0 < w i) → (∀ i, 0 < v i) →
      E w + b = E v + b → w = v) : n ≤ Module.finrank ℝ V := by
  have hb := LinearMap.finrank_le_finrank_of_injective (f := E) (positive_affine_injective E b h)
  simpa using hb

 theorem no_uniform_affine_encoding {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V]
    (h : ∀ n : ℕ, ∃ (E : (Fin n → ℝ) →ₗ[ℝ] V) (b : V),
      ∀ w v : Fin n → ℝ, (∀ i, 0 < w i) → (∀ i, 0 < v i) → E w + b = E v + b → w = v) : False := by
  obtain ⟨E,b,hb⟩ := h (Module.finrank ℝ V + 1)
  have hh := positive_affine_dimension E b hb
  omega

end QBIR21

#print axioms QBIR21.fixed_point_stability
#print axioms QBIR21.parameter_stability
#print axioms QBIR21.parameter_lipschitz
#print axioms QBIR21.continuous_injective_family
#print axioms QBIR21.residual_bound
#print axioms QBIR21.positive_affine_injective
#print axioms QBIR21.positive_affine_dimension
#print axioms QBIR21.no_uniform_affine_encoding

namespace QBIR22

/-- Short time, not weak gravity, makes a bounded Volterra map contractive. -/
theorem short_time (L : ℝ) (hL : 0 ≤ L) : ∃ T : ℝ, 0 < T ∧ 0 ≤ L*T ∧ L*T < 1 := by
  let T : ℝ := 1/(L+1)
  have hp : 0 < L+1 := by linarith
  have ht : 0 < T := div_pos (by norm_num) hp
  refine ⟨T, ht, mul_nonneg hL ht.le, ?_⟩
  dsimp [T]
  rw [← mul_div_assoc, mul_one]
  exact (div_lt_iff₀ hp).2 (by linarith)

/-- Uniform short-time existence and separation with a fixed physical coefficient. -/
theorem volterra_family {S G O : Type*} [MetricSpace S] [MetricSpace G]
    [CompleteSpace G] [Nonempty G] (F : ℝ → S → G → G)
    (E : G → O) (B : G → S → O) (C L : ℝ) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hc : ∀ t, 0 < t → ∀ w x y, dist (F t w x) (F t w y) ≤ C*t*dist x y)
    (hp : ∀ t, 0 < t → ∀ w v x, dist (F t w x) (F t v x) ≤ L*dist w v)
    (he : ∀ t, 0 < t → ∀ w g, F t w g = g → B g w = E g)
    (hs : ∀ g, Function.Injective (B g)) :
    ∃ t : ℝ, 0 < t ∧ ∃ a : S → G, Continuous a ∧ Function.Injective a ∧
      ∀ w, F t w (a w) = a w := by
  obtain ⟨t, ht, hq0, hq⟩ := short_time C hC
  obtain ⟨a, ha, hi, hf⟩ := QBIR21.continuous_injective_family (F t) B E (C*t) L hq0 hq hL (hc t ht) (hp t ht) (he t ht) hs
  exact ⟨t, ht, a, ha, hi, hf⟩

/-- Reduced conformal-time Friedmann constraint and trace residual. -/
def constraint (a v K L g rho : ℝ) : ℝ := v^2+K*a^2-L*a^4/3-g*a^4*rho/3

/-- Conservation and the trace evolution imply exact constraint propagation.
    rho' = -v/a*(4*rho+trace), a'' = -K*a+2*L*a^3/3-g*a^3*trace/6. -/
theorem constraint_derivative (a v w K L g rho dr tr : ℝ) 
    (hc : a*dr = -v*(4*rho+tr))
    (he : w = -K*a+2*L*a^3/3-g*a^3*tr/6) :
    2*v*w+2*K*a*v-4*L*a^3*v/3-g*(4*a^3*v*rho+a^4*dr)/3 = 0 := by
  have hh : a^4*dr = -a^3*v*(4*rho+tr) := by
    calc
      a^4*dr = a^3*(a*dr) := by ring
      _ = _ := by rw [hc]; ring
  rw [he, hh]
  ring

/-- Initial expansion can be selected without changing the couplings. -/
theorem initial_constraint (a K L g rho : ℝ)
    (h : 0 ≤ L*a^4/3+g*a^4*rho/3-K*a^2) :
    ∃ v : ℝ, 0 ≤ v ∧ constraint a v K L g rho = 0 := by
  refine ⟨Real.sqrt (L*a^4/3+g*a^4*rho/3-K*a^2), Real.sqrt_nonneg _, ?_⟩
  unfold constraint
  rw [Real.sq_sqrt h]
  ring

/-- Positive initial expansion is uniquely determined by the constraint. -/
theorem initial_expansion_unique (a v u K L g rho : ℝ) (hv : 0 ≤ v) (hu : 0 ≤ u)
    (h1 : constraint a v K L g rho = 0) (h2 : constraint a u K L g rho = 0) : v = u := by
  unfold constraint at h1 h2
  have h : v^2 = u^2 := by linarith
  rcases (sq_eq_sq_iff_eq_or_eq_neg).mp h with e | e
  · exact e
  · linarith

/-- A fixed initial constraint can instead be imposed by compensating one weight. -/
theorem compensate (c b : ℝ) (hc : c ≠ 0) : ∃ z : ℝ, c*z+b = 0 := by
  refine ⟨-b/c, ?_⟩
  field_simp
  ring

/-- A positive weight remains positive under a sufficiently small compensation. -/
theorem compensate_positive (c b z : ℝ) (hc : c ≠ 0) (_hz : 0 < z)
    (hb : |b/c| < z) : 0 < z-b/c ∧ c*(z-b/c)+b = c*z := by
  constructor
  · linarith [le_abs_self (b/c)]
  · field_simp
    ring

/-- Explicit finite-shell oscillator vector field: uniform local Lipschitz bound
    in the two phase coordinates, for a bounded frequency coefficient. -/
theorem oscillator_bound (q p r s K M : ℝ) (hK : |K| ≤ M) :
    |p-s|+|(-K*q)-(-K*r)| ≤ (1+M)*(|q-r|+|p-s|) := by
  have hM : 0 ≤ M := (abs_nonneg K).trans hK
  rw [show -K*q- -K*r = -K*(q-r) by ring, abs_mul, abs_neg]
  nlinarith [mul_le_mul_of_nonneg_right hK (abs_nonneg (q-r)), mul_nonneg hM (abs_nonneg (p-s)), abs_nonneg (q-r)]

/-- Uniform parameter sensitivity of the oscillator coefficient. -/
theorem oscillator_geometry_bound (m a b A q Q : ℝ) (ha : |a| ≤ A) (hb : |b| ≤ A)
    (hq : |q| ≤ Q) : |m^2*(a^2-b^2)*q| ≤ m^2*(2*A)*Q*|a-b| := by
  have hA : 0 ≤ A := (abs_nonneg a).trans ha
  have hs : |a+b| ≤ 2*A := by
    apply abs_le.mpr
    have ha' := abs_le.mp ha
    have hb' := abs_le.mp hb
    constructor
    · linarith
    · linarith
  have hm : 0 ≤ m^2*(2*A) := mul_nonneg (sq_nonneg m) (by linarith)
  rw [show m^2*(a^2-b^2)*q = m^2*(a+b)*q*(a-b) by ring]
  simp only [abs_mul, abs_of_nonneg (sq_nonneg m)]
  calc
    _ ≤ m^2*(2*A) * |q| * |a-b| := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (sq_nonneg m)) (abs_nonneg q)) (abs_nonneg (a-b))
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq hm) (abs_nonneg (a-b))

/-- The state-dependent trace is locally Lipschitz in its weights at fixed geometry. -/
theorem weighted_source_bound {I : Type*} [Fintype I] (w v u : I → ℝ) (M : ℝ)
    (hu : ∀ i, |u i| ≤ M) :
    |∑ i, (w i-v i)*u i| ≤ ∑ i, M*|w i-v i| := by
  calc
    _ ≤ ∑ i, |(w i-v i)*u i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul, mul_comm M]
      exact mul_le_mul_of_nonneg_left (hu i) (abs_nonneg _)

end QBIR22

#print axioms QBIR22.short_time
#print axioms QBIR22.volterra_family
#print axioms QBIR22.constraint_derivative
#print axioms QBIR22.initial_constraint
#print axioms QBIR22.initial_expansion_unique
#print axioms QBIR22.compensate
#print axioms QBIR22.compensate_positive
#print axioms QBIR22.oscillator_bound
#print axioms QBIR22.oscillator_geometry_bound
#print axioms QBIR22.weighted_source_bound


namespace QBIR23
open MeasureTheory

/-- Integrated angular Gram positivity, with integrability explicit. -/
theorem angular_positive {X : Type*} [MeasurableSpace X] (mu : Measure X)
    (f g : X → ℝ) : 0 ≤ ∫ x, (f x)^2+(g x)^2 ∂mu := by
  apply integral_nonneg
  intro x
  positivity

theorem angular_diagonal {X : Type*} [MeasurableSpace X] (mu : Measure X)
    [IsProbabilityMeasure mu] (phase : X → ℝ) (q : ℝ) :
    (∫ x, (q*Real.cos (phase x))^2+(q*Real.sin (phase x))^2 ∂mu) = q^2 := by
  have h : (fun x => (q*Real.cos (phase x))^2+(q*Real.sin (phase x))^2) = fun _ => q^2 := by
    funext x
    calc
      _ = q^2*((Real.sin (phase x))^2+(Real.cos (phase x))^2) := by ring
      _ = q^2 := by rw [Real.sin_sq_add_cos_sq, mul_one]
  rw [h]
  simp

theorem angular_translation (x y c : ℝ) :
    Real.cos (x+c)*Real.cos (y+c)+Real.sin (x+c)*Real.sin (y+c) = Real.cos (x-y) := by
  rw [← Real.cos_sub]
  congr 1
  ring

theorem angular_kernel_symm (x y : ℝ) : Real.cos (x-y) = Real.cos (y-x) := by
  rw [show y-x = -(x-y) by ring, Real.cos_neg]

theorem angular_kernel_bound (x y : ℝ) : |Real.cos (x-y)| ≤ 1 := by
  exact abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩

/-- Spatial plane waves solve the separated spatial eigenvalue identity. -/
theorem spatial_cos_second (k x : ℝ) :
    HasDerivAt (fun t => -k*Real.sin (k*t)) (-k^2*Real.cos (k*x)) x := by
  have h := ((Real.hasDerivAt_sin (k*x)).comp x ((hasDerivAt_id x).const_mul k)).const_mul (-k)
  convert h using 1
  · rfl
  · ring

theorem spatial_sin_second (k x : ℝ) :
    HasDerivAt (fun t => k*Real.cos (k*t)) (-k^2*Real.sin (k*x)) x := by
  have h := ((Real.hasDerivAt_cos (k*x)).comp x ((hasDerivAt_id x).const_mul k)).const_mul k
  convert h using 1
  · rfl
  · ring

/-- The separated rescaled Klein–Gordon equation. -/
theorem separated_equation (q d k m a : ℝ) (h : d = -(k^2+m^2*a^2)*q) (c : ℝ) :
    d*c+k^2*q*c+m^2*a^2*q*c = 0 := by rw [h]; ring

theorem three_axis_eigenvalue (q c k x y z : ℝ) (h : x^2+y^2+z^2=k^2) :
    -x^2*q*c-y^2*q*c-z^2*q*c = -k^2*q*c := by
  linear_combination -q*c*h

/-- State-independent geometric terms cancel exactly at a common metric. -/
theorem subtraction_cancel (A B u v : ℝ) : (A+B+u)-(A+B+v)=u-v := by ring

theorem massive_difference (m a u v A : ℝ) :
    ((-m^2/a^2)*u+A)-((-m^2/a^2)*v+A)=(-m^2/a^2)*(u-v) := by ring

theorem massless_degeneracy (a u v A : ℝ) :
    (-(0:ℝ)^2/a^2)*u+A = (-(0:ℝ)^2/a^2)*v+A := by simp

/-- Conformal energy and trace conservation in rescaled variables. -/
theorem rescaled_energy_derivative (a v rho dr tr : ℝ)
    (h : a*dr = -v*(4*rho+tr)) :
    4*a^3*v*rho+a^4*dr = -a^3*v*tr := by
  linear_combination a^3*h

theorem constraint_constant (a v rho tr : ℝ → ℝ) (K L g : ℝ)
    (dr : ℝ → ℝ) (ha : ∀ t, HasDerivAt a (v t) t)
    (hv : ∀ t, HasDerivAt v (-K*a t+2*L*(a t)^3/3-g*(a t)^3*tr t/6) t)
    (hr : ∀ t, HasDerivAt rho (dr t) t)
    (hc : ∀ t, a t*dr t = -v t*(4*rho t+tr t)) (t s : ℝ) :
    QBIR22.constraint (a t) (v t) K L g (rho t) = QBIR22.constraint (a s) (v s) K L g (rho s) := by
  have h (u : ℝ) : HasDerivAt (fun x => QBIR22.constraint (a x) (v x) K L g (rho x)) 0 u := by
    have hd := (((hv u).pow 2).add (((ha u).pow 2).const_mul K)).sub ((((ha u).pow 4).const_mul L).div_const 3)
    have he := hd.sub (((((ha u).pow 4).mul (hr u)).const_mul g).div_const 3)
    unfold QBIR22.constraint
    have he' : HasDerivAt (fun x => v x ^ 2 + K * a x ^ 2 - L * a x ^ 4 / 3 - g * (a x ^ 4 * rho x) / 3) _ u := he
    have hz := he'.congr_deriv (show _ = (0 : ℝ) by
      have hh := QBIR22.constraint_derivative (a u) (v u) _ K L g (rho u) (dr u) (tr u) (hc u) rfl
      norm_num [Pi.pow_apply] at hh ⊢
      linear_combination hh)
    convert hz using 1
    funext x
    ring
  exact is_const_of_deriv_eq_zero (fun u => (h u).differentiableAt) (fun u => (h u).deriv) t s

theorem constraint_propagation (a v rho tr : ℝ → ℝ) (K L g : ℝ)
    (dr : ℝ → ℝ) (ha : ∀ t, HasDerivAt a (v t) t)
    (hv : ∀ t, HasDerivAt v (-K*a t+2*L*(a t)^3/3-g*(a t)^3*tr t/6) t)
    (hr : ∀ t, HasDerivAt rho (dr t) t)
    (hc : ∀ t, a t*dr t = -v t*(4*rho t+tr t))
    (hs : QBIR22.constraint (a 0) (v 0) K L g (rho 0)=0) (t : ℝ) :
    QBIR22.constraint (a t) (v t) K L g (rho t)=0 :=
  (constraint_constant a v rho tr K L g dr ha hv hr hc t 0).trans hs

/-- An arbitrary finite number of independent perturbations survives one linear constraint. -/
def compensated {I : Type*} [Fintype I] (c : I → ℝ) (d z : ℝ) (w : I → ℝ) : ℝ :=
  z-(∑ i, c i*w i)/d

theorem compensated_constraint {I : Type*} [Fintype I] (c : I → ℝ) (d z : ℝ)
    (hd : d ≠ 0) (w : I → ℝ) :
    d*compensated c d z w+(∑ i, c i*w i)=d*z := by
  unfold compensated
  field_simp
  ring

theorem compensated_positive {I : Type*} [Fintype I] (c : I → ℝ) (d z : ℝ)
    (w : I → ℝ) (h : |(∑ i, c i*w i)/d| < z) : 0 < compensated c d z w := by
  unfold compensated
  linarith [le_abs_self ((∑ i, c i*w i)/d)]

theorem compensated_chart_injective {I : Type*} [Fintype I] (c : I → ℝ) (d z : ℝ) :
    Function.Injective (fun w : I → ℝ => (w, compensated c d z w)) := by
  intro w v h
  exact congrArg Prod.fst h

theorem compensated_chart_continuous {I : Type*} [Fintype I] (c : I → ℝ) (d z : ℝ) :
    Continuous (fun w : I → ℝ => (w, compensated c d z w)) := by
  unfold compensated
  fun_prop

/-- A uniform positive lower scale bound controls inverse scale factors. -/
theorem inverse_scale_bound (a b r : ℝ) (hr : 0 < r) (ha : r ≤ a) (hb : r ≤ b) :
    |1/a-1/b| ≤ |a-b|/r^2 := by
  have ap : 0 < a := hr.trans_le ha
  have bp : 0 < b := hr.trans_le hb
  have hp : 0 < a*b := mul_pos ap bp
  have hh : r^2 ≤ a*b := by nlinarith [mul_le_mul ha hb hr.le ap.le]
  rw [show 1/a-1/b = (b-a)/(a*b) by field_simp, abs_div, abs_of_pos hp, abs_sub_comm b a]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos hr) hh

theorem square_difference_bound (a b R : ℝ) (ha : |a| ≤ R) (hb : |b| ≤ R) :
    |a^2-b^2| ≤ 2*R * |a-b| := by
  have hs : |a+b| ≤ 2*R := by
    apply abs_le.mpr
    have h1 := abs_le.mp ha
    have h2 := abs_le.mp hb
    constructor <;> linarith
  rw [show a^2-b^2=(a+b)*(a-b) by ring, abs_mul]
  exact mul_le_mul_of_nonneg_right hs (abs_nonneg _)

theorem source_joint_split (w v u z : ℝ) : w*u-v*z=(w-v)*u+v*(u-z) := by ring

theorem source_joint_bound (w v u z M B : ℝ) (hu : |u| ≤ M) (hv : |v| ≤ B) :
    |w*u-v*z| ≤ M * |w-v| + B * |u-z| := by
  rw [source_joint_split]
  calc
    _ ≤ |(w-v)*u|+|v*(u-z)| := by
      apply abs_le.mpr
      constructor <;> linarith [neg_abs_le ((w-v)*u), neg_abs_le (v*(u-z)), le_abs_self ((w-v)*u), le_abs_self (v*(u-z))]
    _ ≤ _ := by
      rw [abs_mul, abs_mul, mul_comm M]
      exact add_le_add (mul_le_mul_of_nonneg_left hu (abs_nonneg _)) (mul_le_mul_of_nonneg_right hv (abs_nonneg _))

theorem finite_source_joint_bound {I : Type*} [Fintype I] (w v u z : I → ℝ) (M B : ℝ)
    (hu : ∀ i, |u i| ≤ M) (hv : ∀ i, |v i| ≤ B) :
    |∑ i, (w i*u i-v i*z i)| ≤ ∑ i, (M * |w i-v i| + B * |u i-z i|) := by
  calc
    _ ≤ ∑ i, |w i*u i-v i*z i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := Finset.sum_le_sum fun i _ => source_joint_bound _ _ _ _ _ _ (hu i) (hv i)

/-- Nonlinear encoders must be injective whenever the realized family is injective. -/
theorem nonlinear_encoder {S G P : Type*} (a : S → G) (e : S → P) (d : P → G)
    (ha : Function.Injective a) (h : ∀ w, d (e w)=a w) : Function.Injective e := by
  intro w v he
  apply ha
  rw [← h w, ← h v, he]

/-- A topological obstruction is isolated explicitly, not asserted as a proved dimension theorem. -/
theorem nonlinear_obstruction {S G P : Type*} [TopologicalSpace S] [TopologicalSpace P]
    (a : S → G) (ha : Function.Injective a)
    (hdim : ∀ e : S → P, Continuous e → ¬ Function.Injective e)
    (e : S → P) (d : P → G) (he : Continuous e) (h : ∀ w, d (e w)=a w) : False :=
  hdim e he (nonlinear_encoder a e d ha h)

end QBIR23

#print axioms QBIR23.angular_positive
#print axioms QBIR23.angular_diagonal
#print axioms QBIR23.angular_translation
#print axioms QBIR23.angular_kernel_symm
#print axioms QBIR23.angular_kernel_bound
#print axioms QBIR23.spatial_cos_second
#print axioms QBIR23.spatial_sin_second
#print axioms QBIR23.separated_equation
#print axioms QBIR23.three_axis_eigenvalue
#print axioms QBIR23.subtraction_cancel
#print axioms QBIR23.massive_difference
#print axioms QBIR23.massless_degeneracy
#print axioms QBIR23.rescaled_energy_derivative
#print axioms QBIR23.constraint_constant
#print axioms QBIR23.constraint_propagation
#print axioms QBIR23.compensated_constraint
#print axioms QBIR23.compensated_positive
#print axioms QBIR23.compensated_chart_injective
#print axioms QBIR23.compensated_chart_continuous
#print axioms QBIR23.inverse_scale_bound
#print axioms QBIR23.square_difference_bound
#print axioms QBIR23.source_joint_split
#print axioms QBIR23.source_joint_bound
#print axioms QBIR23.finite_source_joint_bound
#print axioms QBIR23.nonlinear_encoder
#print axioms QBIR23.nonlinear_obstruction

namespace QBIR24
open Filter Set MeasureTheory
open scoped Topology BigOperators

/-- Local equality of smooth towers propagates to every jet on an open interval. -/
theorem local_tower_equal (U V : ℕ → ℝ → ℝ) (hU : QBIR17.Tower U)
    (hV : QBIR17.Tower V) (s : Set ℝ) (hs : IsOpen s)
    (h : Set.EqOn (U 0) (V 0) s) : ∀ j, Set.EqOn (U j) (V j) s := by
  intro j
  induction j with
  | zero => exact h
  | succ j ih =>
    intro t ht
    have e : U j =ᶠ[𝓝 t] V j := Filter.mem_of_superset (hs.mem_nhds ht) fun x hx => ih hx
    exact ((hU j t).congr_of_eventuallyEq e.symm).unique (hV j t)

/-- Local equality of finite weighted mode sums determines all their jets. -/
theorem local_weighted_jets {I : Type*} [Fintype I] (U : I → ℕ → ℝ → ℝ)
    (hu : ∀ i, QBIR17.Tower (U i)) (w v : I → ℝ) (s : Set ℝ) (hs : IsOpen s)
    (h : Set.EqOn (fun t => ∑ i, w i*U i 0 t) (fun t => ∑ i, v i*U i 0 t) s) :
    ∀ j, Set.EqOn (fun t => ∑ i, w i*U i j t) (fun t => ∑ i, v i*U i j t) s := by
  have ht (z : I → ℝ) : QBIR17.Tower (fun j t => ∑ i, z i*U i j t) := by
    intro j t
    apply HasDerivAt.fun_sum
    intro i _
    exact (hu i j t).const_mul (z i)
  exact local_tower_equal _ _ (ht w) (ht v) s hs h

/-- A massive trace on any open neighborhood of the initial time separates weights. -/
theorem local_trace_separation {I : Type*} [Fintype I] [DecidableEq I]
    (k : I → ℝ) (hk : Function.Injective k)
    (U : ℝ → ℕ → ℝ → ℝ) (W : ℕ → ℝ → ℝ)
    (hu : ∀ x, QBIR17.Tower (U x)) (hw : QBIR17.Tower W)
    (su : ∀ x j, ContDiff ℝ ⊤ (U x j)) (sw : ∀ j, ContDiff ℝ ⊤ (W j))
    (he : ∀ x t, U x 3 t = -4*(x+W 0 t)*U x 1 t-2*W 1 t*U x 0 t)
    (h0 : ∀ x, U x 0 0 = 1) (h1 : ∀ x, U x 1 0 = 0)
    (h2 : ∀ x, U x 2 0 = -2*x-2*W 0 0)
    (m : ℝ) (hm : m ≠ 0) (a A : ℝ → ℝ) (s : Set ℝ) (hs : IsOpen s)
    (hz : 0 ∈ s) (ha : ∀ t ∈ s, a t ≠ 0) (w v : I → ℝ)
    (h : Set.EqOn (fun t => (-m^2/(a t)^2)*(∑ i, w i*U (k i) 0 t)+A t)
      (fun t => (-m^2/(a t)^2)*(∑ i, v i*U (k i) 0 t)+A t) s) : w=v := by
  have hb : Set.EqOn (fun t => ∑ i, w i*U (k i) 0 t) (fun t => ∑ i, v i*U (k i) 0 t) s := by
    intro t ht
    exact QBIR19.physical_trace_cancel m (a t) (A t) _ _ hm (ha t ht) (h ht)
  have hj := local_weighted_jets (fun i => U (k i)) (fun i => hu (k i)) w v s hs hb
  apply QBIR18.continuous_even_separation k hk U W hu hw su sw he h0 h1 h2
  funext n
  exact hj (2*n) hz

/-- Exact rescaled energy of a real conformally coupled massive mode. -/
def energy (k m a q p : ℝ) : ℝ := p^2+(k^2+m^2*a^2)*q^2

theorem energy_nonneg (k m a q p : ℝ) : 0 ≤ energy k m a q p := by
  unfold energy
  positivity

theorem energy_controls_p (k m a q p : ℝ) : p^2 ≤ energy k m a q p := by
  unfold energy
  have h : 0 ≤ (k^2+m^2*a^2)*q^2 := by positivity
  linarith

theorem energy_controls_q (k m a q p : ℝ) : k^2*q^2 ≤ energy k m a q p := by
  unfold energy
  nlinarith [sq_nonneg p, mul_nonneg (mul_nonneg (sq_nonneg m) (sq_nonneg a)) (sq_nonneg q)]

theorem energy_balance (k m a v q p dp : ℝ) (h : dp = -(k^2+m^2*a^2)*q) :
    2*p*dp+2*m^2*a*v*q^2+2*(k^2+m^2*a^2)*q*p = 2*m^2*a*v*q^2 := by
  rw [h]
  ring

/-- Actual time derivative, not just a formal energy identity. -/
theorem energy_hasDeriv (k m : ℝ) (a q p : ℝ → ℝ) (t v : ℝ)
    (ha : HasDerivAt a v t) (hq : HasDerivAt q (p t) t)
    (hp : HasDerivAt p (-(k^2+m^2*(a t)^2)*q t) t) :
    HasDerivAt (fun x => energy k m (a x) (q x) (p x)) (2*m^2*a t*v*(q t)^2) t := by
  have hK := (((ha.pow 2).const_mul (m^2)).const_add (k^2))
  have h := (hp.pow 2).add (hK.mul (hq.pow 2))
  have h' : HasDerivAt (fun x => energy k m (a x) (q x) (p x)) _ t := h
  apply h'.congr_deriv
  norm_num [Pi.pow_apply]
  ring

/-- Finite positive mode additions preserve the rescaled conservation equation. -/
theorem weighted_energy_balance {I : Type*} [Fintype I] (w k q p : I → ℝ)
    (m a v : ℝ) (dp : I → ℝ) (h : ∀ i, dp i = -(k i^2+m^2*a^2)*q i) :
    (∑ i, w i*(2*p i*dp i+2*m^2*a*v*q i^2+2*(k i^2+m^2*a^2)*q i*p i)) =
      2*m^2*a*v*(∑ i, w i*q i^2) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [energy_balance _ _ _ _ _ _ _ (h i)]
  ring

/-- Exact physical density and trace for the finite smooth state difference. -/
def density (a e : ℝ) : ℝ := e/(2*a^4)
def trace (a m u : ℝ) : ℝ := -m^2*u/a^2

theorem density_nonneg (a e : ℝ) (he : 0 ≤ e) : 0 ≤ density a e := by
  unfold density
  positivity

theorem physical_conservation (a v m e u : ℝ) (ha : a ≠ 0) :
    a*(m^2*a*v*u/a^4-2*e*v/a^5) = -v*(4*density a e+trace a m u) := by
  unfold density trace
  field_simp
  ring

/-- The fixed-initial-geometry constraint is exactly one weighted energy condition. -/
theorem equal_density_constraint (a v K L g e f : ℝ) (ha : a ≠ 0) (hg : g ≠ 0)
    (h : QBIR22.constraint a v K L g (density a e) = QBIR22.constraint a v K L g (density a f)) : e=f := by
  unfold QBIR22.constraint density at h
  have hh : g*e=g*f := by
    field_simp at h
    linarith
  exact mul_left_cancel₀ hg hh

/-- A positive background plus a finite positive energy update stays positive. -/
theorem total_density_positive {I : Type*} [Fintype I] (a m b : ℝ) (w k q p : I → ℝ)
    (hb : 0 < b) (hw : ∀ i, 0 ≤ w i) :
    0 < b+density a (∑ i, w i*energy (k i) m a (q i) (p i)) := by
  have hs : 0 ≤ ∑ i, w i * energy (k i) m a (q i) (p i) := by
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (energy_nonneg (k i) m a (q i) (p i))
  have h := density_nonneg a _ hs
  linarith

/-- The compensating energy coefficient is nonzero for a massive normalized mode. -/
theorem normalized_energy_positive (k m a : ℝ) (hm : m ≠ 0) (ha : a ≠ 0) :
    0 < energy k m a 1 0 := by
  unfold energy
  have h := mul_pos (sq_pos_of_ne_zero hm) (sq_pos_of_ne_zero ha)
  nlinarith [sq_nonneg k]

/-- Positivity of the compensator on an explicit weighted budget. -/
theorem compensation_budget {I : Type*} [Fintype I] (c w : I → ℝ) (d z : ℝ)
    (hd : 0 < d) (h : ∑ i, c i*w i < d*z) : 0 < QBIR23.compensated c d z w := by
  unfold QBIR23.compensated
  have hh : (∑ i, c i*w i) / d < z := (div_lt_iff₀ hd).2 (by simpa only [mul_comm z d] using h)
  linarith

/-- Finite weighted positive covariance updates, integrated over directions. -/
theorem integrated_gram_positive {X I : Type*} [MeasurableSpace X] [Fintype I]
    (mu : Measure X) (w : I → ℝ) (f g : I → X → ℝ) (hw : ∀ i, 0 ≤ w i) :
    0 ≤ ∑ i, w i*(∫ x, (f i x)^2+(g i x)^2 ∂mu) := by
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (QBIR23.angular_positive mu (f i) (g i))

/-- Exact diagonal of the angular Gram update. -/
theorem integrated_gram_diagonal {X I : Type*} [MeasurableSpace X] [Fintype I]
    (mu : Measure X) [IsProbabilityMeasure mu] (w q : I → ℝ) (phase : I → X → ℝ) :
    (∑ i, w i*(∫ x, (q i*Real.cos (phase i x))^2+(q i*Real.sin (phase i x))^2 ∂mu)) =
      ∑ i, w i*(q i)^2 := by
  apply Finset.sum_congr rfl
  intro i _
  rw [QBIR23.angular_diagonal mu (phase i) (q i)]

end QBIR24

#print axioms QBIR24.local_tower_equal
#print axioms QBIR24.local_weighted_jets
#print axioms QBIR24.local_trace_separation
#print axioms QBIR24.energy_nonneg
#print axioms QBIR24.energy_controls_p
#print axioms QBIR24.energy_controls_q
#print axioms QBIR24.energy_balance
#print axioms QBIR24.energy_hasDeriv
#print axioms QBIR24.weighted_energy_balance
#print axioms QBIR24.density_nonneg
#print axioms QBIR24.physical_conservation
#print axioms QBIR24.equal_density_constraint
#print axioms QBIR24.total_density_positive
#print axioms QBIR24.normalized_energy_positive
#print axioms QBIR24.compensation_budget
#print axioms QBIR24.integrated_gram_positive
#print axioms QBIR24.integrated_gram_diagonal

namespace QBIR25
open Set
open scoped BigOperators Topology

/-- A nonempty open positive chart with a positive compensating mode. -/
def budget {I : Type*} [Fintype I] (c : I → ℝ) (d z : ℝ) : Set (I → ℝ) :=
  {w | (∀ i, 0 < w i) ∧ ∑ i, c i * w i < d*z}

theorem budget_open {I : Type*} [Fintype I] (c : I → ℝ) (d z : ℝ) :
    IsOpen (budget c d z) := by
  have h₁ : IsOpen {w : I → ℝ | ∀ i, 0 < w i} := by
    rw [show {w : I → ℝ | ∀ i, 0 < w i} = ⋂ i : I, {w | 0 < w i} by ext w; simp]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
  have h₂ : Continuous (fun w : I → ℝ => ∑ i, c i * w i) := by fun_prop
  exact h₁.inter (isOpen_lt h₂ continuous_const)

theorem budget_nonempty {I : Type*} [Fintype I] (c : I → ℝ) (d z : ℝ)
    (hd : 0 < d) (hz : 0 < z) : (budget c d z).Nonempty := by
  let C : ℝ := ∑ i, |c i|
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ => abs_nonneg (c i)
  let e : ℝ := d*z/(C+1)
  have he : 0 < e := div_pos (mul_pos hd hz) (by linarith)
  refine ⟨fun _ => e, fun _ => he, ?_⟩
  change (∑ i, c i * e) < d*z
  have hsum : (∑ i, c i) ≤ C := Finset.sum_le_sum fun i _ => le_abs_self (c i)
  rw [← Finset.sum_mul]
  calc
    _ ≤ C*e := mul_le_mul_of_nonneg_right hsum he.le
    _ < d*z := by
      dsimp [e]
      rw [← mul_div_assoc]
      apply (div_lt_iff₀ (by linarith : 0 < C+1)).2
      nlinarith [mul_pos hd hz]

theorem budget_compensator {I : Type*} [Fintype I] (c : I → ℝ) (d z : ℝ)
    (hd : 0 < d) (w : I → ℝ) (hw : w ∈ budget c d z) :
    0 < QBIR23.compensated c d z w ∧
    d*QBIR23.compensated c d z w+∑ i, c i*w i=d*z :=
  ⟨QBIR24.compensation_budget c w d z hd hw.2,
    QBIR23.compensated_constraint c d z hd.ne' w⟩

/-- Finite mode force in the reduced trace equation, excluding the vacuum term. -/
def force {I : Type*} [Fintype I] (g m a : ℝ) (w q : I → ℝ) : ℝ :=
  g*m^2*a*(∑ i, w i*q i^2)/6

theorem trace_force {I : Type*} [Fintype I] (g m a : ℝ) (w q : I → ℝ) (ha : a ≠ 0) :
    -g*a^3*QBIR24.trace a m (∑ i, w i*q i^2)/6 = force g m a w q := by
  unfold QBIR24.trace force
  field_simp

theorem force_nonneg {I : Type*} [Fintype I] (g m a : ℝ) (w q : I → ℝ)
    (hg : 0 ≤ g) (ha : 0 ≤ a) (hw : ∀ i, 0 ≤ w i) : 0 ≤ force g m a w q := by
  have h : 0 ≤ ∑ i, w i*q i^2 := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  unfold force
  positivity

theorem force_split {I : Type*} [Fintype I] (g m a b : ℝ) (w v q p : I → ℝ) :
    force g m a w q-force g m b v p =
      g*m^2/6*((a-b)*(∑ i, w i*q i^2)+b*((∑ i, w i*q i^2)-(∑ i, v i*p i^2))) := by
  unfold force
  ring

theorem mode_force_split (k m a b q p : ℝ) :
    -(k^2+m^2*a^2)*q-(-(k^2+m^2*b^2)*p) =
      -(k^2+m^2*a^2)*(q-p)-m^2*(a^2-b^2)*p := by ring

theorem mode_force_bound (k m a b q p R Q : ℝ)
    (ha : |a| ≤ R) (hb : |b| ≤ R) (hp : |p| ≤ Q) :
    |-(k^2+m^2*a^2)*q-(-(k^2+m^2*b^2)*p)| ≤
      (k^2+m^2*a^2)*|q-p|+m^2*(2*R*|a-b|)*Q := by
  rw [mode_force_split]
  have hK : 0 ≤ k^2+m^2*a^2 := by positivity
  have hR : 0 ≤ R := (abs_nonneg a).trans ha
  have hD : 0 ≤ 2*R*|a-b| := by positivity
  calc
    _ ≤ |-(k^2+m^2*a^2)*(q-p)|+|m^2*(a^2-b^2)*p| := by
      apply abs_le.mpr
      constructor <;> linarith [neg_abs_le (-(k^2+m^2*a^2)*(q-p)), le_abs_self (-(k^2+m^2*a^2)*(q-p)), neg_abs_le (m^2*(a^2-b^2)*p), le_abs_self (m^2*(a^2-b^2)*p)]
    _ = (k^2+m^2*a^2)*|q-p|+m^2 * |a^2-b^2| * |p| := by
      simp only [abs_mul, abs_neg, abs_of_nonneg hK, abs_of_nonneg (sq_nonneg m)]
    _ ≤ _ := add_le_add_right (mul_le_mul (mul_le_mul_of_nonneg_left
      (QBIR23.square_difference_bound a b R ha hb) (sq_nonneg m)) hp (abs_nonneg p)
      (mul_nonneg (sq_nonneg m) hD)) _

/-- The exact common-background cancellation needs no perturbative expansion. -/
theorem common_background {S G O : Type*} (a : S → G) (vac : G → O)
    [AddLeftCancelSemigroup O] (matter : G → S → O) (geom : G → O)
    (h : ∀ w, vac (a w)+matter (a w) w=geom (a w))
    (hi : ∀ x, Function.Injective (matter x)) : Function.Injective a := by
  intro w v e
  apply hi (a w)
  have hv := h v
  rw [← e] at hv
  exact add_left_cancel ((h w).trans hv.symm)

end QBIR25

#print axioms QBIR25.budget_open
#print axioms QBIR25.budget_nonempty
#print axioms QBIR25.budget_compensator
#print axioms QBIR25.trace_force
#print axioms QBIR25.force_nonneg
#print axioms QBIR25.force_split
#print axioms QBIR25.mode_force_split
#print axioms QBIR25.mode_force_bound
#print axioms QBIR25.common_background

namespace QBIR26
open Set

/-- A common-background trace equation separates actual solutions, provided the
    background-dependent mode towers satisfy the stated analytic hypotheses.
    The existence of those solutions is deliberately not asserted here. -/
theorem local_geometry_injective {I G : Type*} [Fintype I] [DecidableEq I]
    (k : I → ℝ) (hk : Function.Injective k)
    (U : G → ℝ → ℕ → ℝ → ℝ) (W : G → ℕ → ℝ → ℝ)
    (hu : ∀ x j, QBIR17.Tower (U x j)) (hw : ∀ x, QBIR17.Tower (W x))
    (su : ∀ x j n, ContDiff ℝ ⊤ (U x j n))
    (sw : ∀ x n, ContDiff ℝ ⊤ (W x n))
    (he : ∀ x j t, U x j 3 t = -4*(j+W x 0 t)*U x j 1 t-2*W x 1 t*U x j 0 t)
    (h0 : ∀ x j, U x j 0 0 = 1) (h1 : ∀ x j, U x j 1 0 = 0)
    (h2 : ∀ x j, U x j 2 0 = -2*j-2*W x 0 0)
    (m : ℝ) (hm : m ≠ 0) (a A T : G → ℝ → ℝ)
    (s : Set ℝ) (hs : IsOpen s) (hz : 0 ∈ s)
    (ha : ∀ x t, t ∈ s → a x t ≠ 0)
    (F : (I → ℝ) → G)
    (hF : ∀ w t, t ∈ s →
      (-m^2/(a (F w) t)^2)*(∑ i, w i*U (F w) (k i) 0 t)+A (F w) t = T (F w) t) :
    Function.Injective F := by
  intro w v e
  apply QBIR24.local_trace_separation k hk (U (F w)) (W (F w))
    (hu (F w)) (hw (F w)) (su (F w)) (sw (F w)) (he (F w))
    (h0 (F w)) (h1 (F w)) (h2 (F w)) m hm (a (F w)) (A (F w)) s hs hz (ha (F w)) w v
  intro t ht
  have hv := hF v t ht
  rw [← e] at hv
  exact (hF w t ht).trans hv.symm

/-- Restriction of an injective family to any admissible parameter set. -/
theorem admissible_injective {S G : Type*} (F : S → G) (h : Function.Injective F)
    (B : Set S) : Function.Injective (fun w : B => F w.val) := by
  intro w v e
  exact Subtype.ext (h e)

/-- An exact decoder cannot hide failure of injectivity of the encoder. -/
theorem encoder_injective {S G P : Type*} (F : S → G) (E : S → P) (D : P → G)
    (hF : Function.Injective F) (h : ∀ w, D (E w) = F w) : Function.Injective E := by
  intro w v e
  apply hF
  exact (h w).symm.trans ((congrArg D e).trans (h v))

/-- The topological obstruction is isolated as an explicit external input.
    No continuity of the decoder is required. -/
theorem continuous_encoding_obstruction {S G P : Type*} [TopologicalSpace S]
    [TopologicalSpace P] (F : S → G) (E : S → P) (D : P → G)
    (hF : Function.Injective F) (h : ∀ w, D (E w) = F w)
    (hc : Continuous E) (hdim : ∀ f : S → P, Continuous f → ¬ Function.Injective f) : False :=
  hdim E hc (encoder_injective F E D hF h)

/-- The budget construction supplies a nonempty open domain, not merely a
    collection of isolated admissible states. -/
theorem open_admissible_domain {I : Type*} [Fintype I] (c : I → ℝ) (d z : ℝ)
    (hd : 0 < d) (hz : 0 < z) :
    ∃ B : Set (I → ℝ), IsOpen B ∧ B.Nonempty ∧
      ∀ w ∈ B, (∀ i, 0 < w i) ∧ 0 < QBIR23.compensated c d z w ∧
        d*QBIR23.compensated c d z w+∑ i, c i*w i=d*z := by
  refine ⟨QBIR25.budget c d z, QBIR25.budget_open c d z,
    QBIR25.budget_nonempty c d z hd hz, ?_⟩
  intro w hw
  exact ⟨hw.1, QBIR25.budget_compensator c d z hd w hw⟩

end QBIR26

#print axioms QBIR26.local_geometry_injective
#print axioms QBIR26.admissible_injective
#print axioms QBIR26.encoder_injective
#print axioms QBIR26.continuous_encoding_obstruction
#print axioms QBIR26.open_admissible_domain

namespace QBIR27
open Set Filter
open scoped Topology BigOperators

def moment {I : Type*} [Fintype I] (k c : I → ℝ)
    (U : I → ℕ → ℝ → ℝ) (r j : ℕ) (t : ℝ) : ℝ :=
  ∑ i, (c i * k i ^ r) * U i j t

theorem moment_derivative {I : Type*} [Fintype I] (k c : I → ℝ)
    (U : I → ℕ → ℝ → ℝ) (j r : ℕ) (t : ℝ)
    (h : ∀ i, HasDerivAt (U i j) (U i (j+1) t) t) :
    HasDerivAt (moment k c U r j) (moment k c U r (j+1) t) t := by
  unfold moment
  apply HasDerivAt.fun_sum
  intro i _
  exact (h i).const_mul (c i * k i ^ r)

theorem moment_recurrence {I : Type*} [Fintype I] (k c : I → ℝ)
    (U : I → ℕ → ℝ → ℝ) (V D t : ℝ) (r : ℕ)
    (h : ∀ i, U i 3 t = -4*(k i+V)*U i 1 t-2*D*U i 0 t) :
    moment k c U r 3 t = -4*moment k c U (r+1) 1 t -
      4*V*moment k c U r 1 t - 2*D*moment k c U r 0 t := by
  unfold moment
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [h i, pow_succ]
  ring

theorem moment_initial {I : Type*} [Fintype I] (k c : I → ℝ)
    (U : I → ℕ → ℝ → ℝ) (V : ℝ) (r : ℕ)
    (h0 : ∀ i, U i 0 0 = 1) (h2 : ∀ i, U i 2 0 = -2*k i-2*V) :
    moment k c U r 2 0 = -2*moment k c U (r+1) 0 0 - 2*V*moment k c U r 0 0 := by
  unfold moment
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [h2 i, h0 i, pow_succ]
  ring

/-- Three derivatives suffice for each induction step. The local constant
    principle is stated explicitly, rather than assuming infinite smoothness. -/
theorem finite_regular_separation {I : Type*} [Fintype I] [DecidableEq I]
    (k c : I → ℝ) (hk : Function.Injective k) (U : I → ℕ → ℝ → ℝ)
    (V D : ℝ → ℝ) (s : Set ℝ) (hs : IsOpen s) (hz : 0 ∈ s)
    (hd : ∀ i j t, j < 3 → t ∈ s → HasDerivAt (U i j) (U i (j+1) t) t)
    (he : ∀ i t, t ∈ s → U i 3 t = -4*(k i+V t)*U i 1 t-2*D t*U i 0 t)
    (h0 : ∀ i, U i 0 0 = 1) (h2 : ∀ i, U i 2 0 = -2*k i-2*V 0)
    (hc : ∀ f : ℝ → ℝ, (∀ t ∈ s, HasDerivAt f 0 t) → f 0 = 0 → ∀ t ∈ s, f t = 0)
    (hm : ∀ t ∈ s, moment k c U 0 0 t = 0) : c = 0 := by
  have step (r j : ℕ) (hj : j < 3) (h : ∀ t ∈ s, moment k c U r j t = 0) :
      ∀ t ∈ s, moment k c U r (j+1) t = 0 := by
    intro t ht
    have e : moment k c U r j =ᶠ[𝓝 t] (fun _ : ℝ => (0 : ℝ)) :=
      Filter.mem_of_superset (hs.mem_nhds ht) fun x hx => h x hx
    exact (moment_derivative k c U j r t (fun i => hd i j t hj ht)).unique
      ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq e)
  have all : ∀ r t, t ∈ s → moment k c U r 0 t = 0 := by
    intro r
    induction r with
    | zero => exact hm
    | succ r ih =>
      have h1 := step r 0 (by decide) ih
      have h22 := step r 1 (by decide) h1
      have h3 := step r 2 (by decide) h22
      apply hc
      · intro t ht
        have e := moment_recurrence k c U (V t) (D t) t r (fun i => he i t ht)
        rw [h3 t ht, h1 t ht, ih t ht] at e
        have z : moment k c U (r+1) 1 t = 0 := by linarith
        exact (moment_derivative k c U 0 (r+1) t (fun i => hd i 0 t (by decide) ht)).congr_deriv z
      · have e := moment_initial k c U (V 0) r h0 h2
        rw [h22 0 hz, ih 0 hz] at e
        linarith
  apply QBIR11.moment_map_injective k hk
  funext r
  have e := all r 0 hz
  change (∑ i, c i * k i ^ r) = ∑ i, (0 : I → ℝ) i * k i ^ r
  simpa [moment, h0] using e

end QBIR27

#print axioms QBIR27.moment_derivative
#print axioms QBIR27.moment_recurrence
#print axioms QBIR27.moment_initial
#print axioms QBIR27.finite_regular_separation

namespace QBIR28
open scoped BigOperators

/-- A finite positive mode sum is bounded uniformly in the weights. -/
theorem weighted_square_bound {I : Type*} [Fintype I] (w q : I → ℝ) (B Q : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hb : ∑ i, w i ≤ B) (hq : ∀ i, |q i| ≤ Q) (_hQ : 0 ≤ Q) :
    ∑ i, w i * q i ^ 2 ≤ B * Q ^ 2 := by
  calc
    _ ≤ ∑ i, w i * Q ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (hw i)
      have h := abs_le.mp (hq i)
      nlinarith [mul_nonneg (sub_nonneg.mpr h.2) (show 0 ≤ Q + q i by linarith)]
    _ = (∑ i, w i) * Q ^ 2 := by rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hb (sq_nonneg Q)

/-- The finite source has a uniform Lipschitz bound in the mode amplitudes. -/
theorem weighted_square_difference {I : Type*} [Fintype I] (w q p : I → ℝ) (Q : ℝ)
    (hq : ∀ i, |q i| ≤ Q) (hp : ∀ i, |p i| ≤ Q) :
    |(∑ i, w i * q i ^ 2) - ∑ i, w i * p i ^ 2| ≤
      ∑ i, |w i| * (2 * Q * |q i - p i|) := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, |w i * q i ^ 2 - w i * p i ^ 2| := by
      apply Finset.abs_sum_le_sum_abs
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      rw [← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_left (QBIR23.square_difference_bound _ _ Q (hq i) (hp i)) (abs_nonneg _)

/-- Uniform time selection for a bounded perturbation of a Volterra map. -/
theorem common_time (C M R : ℝ) (hC : 0 ≤ C) (hM : 0 ≤ M) (hR : 0 < R) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ C*t < 1 ∧ M*t ≤ R := by
  let t := min (1/(C+1)) (R/(M+1))
  have hc : 0 < C+1 := by linarith
  have hm : 0 < M+1 := by linarith
  have ht : 0 < t := lt_min (div_pos one_pos hc) (div_pos hR hm)
  have h1 : t ≤ 1/(C+1) := min_le_left _ _
  have h2 : t ≤ R/(M+1) := min_le_right _ _
  have h3 := (le_div_iff₀ hc).mp h1
  have h4 := (le_div_iff₀ hm).mp h2
  refine ⟨t, ht, ?_, ?_, ?_⟩
  · nlinarith [mul_nonneg hC ht.le]
  · nlinarith
  · nlinarith

/-- Adding a finite state correction preserves the Lipschitz estimate. -/
theorem perturbation_lipschitz {G Y : Type*} [MetricSpace G] [NormedAddCommGroup Y]
    (A B : G → Y) (L M : ℝ)
    (ha : ∀ x y, ‖A x - A y‖ ≤ L * dist x y)
    (hb : ∀ x y, ‖B x - B y‖ ≤ M * dist x y) :
    ∀ x y, ‖(A x+B x)-(A y+B y)‖ ≤ (L+M)*dist x y := by
  intro x y
  rw [show A x+B x-(A y+B y)=(A x-A y)+(B x-B y) by abel]
  calc
    _ ≤ ‖A x-A y‖+‖B x-B y‖ := norm_add_le _ _
    _ ≤ L*dist x y+M*dist x y := add_le_add (ha x y) (hb x y)
    _ = _ := by ring

/-- Uniform self-map estimate on a closed ball from a displacement bound. -/
theorem ball_invariant {G : Type*} [MetricSpace G] (F : G → G) (x : G) (R M t : ℝ)
    (h : ∀ y, dist y x ≤ R → dist (F y) x ≤ M*t) (ht : M*t ≤ R) :
    ∀ y, dist y x ≤ R → dist (F y) x ≤ R := by
  intro y hy
  exact (h y hy).trans ht

/-- Fixed point on a complete closed ball, rather than on the entire ambient space. -/
theorem closed_ball_fixed_point {G : Type*} [MetricSpace G] [CompleteSpace G]
    (F : G → G) (x : G) (R q : ℝ) (hR : 0 ≤ R) (hq : 0 ≤ q) (hq1 : q < 1)
    (hm : ∀ y ∈ Metric.closedBall x R, F y ∈ Metric.closedBall x R)
    (hc : ∀ y ∈ Metric.closedBall x R, ∀ z ∈ Metric.closedBall x R,
      dist (F y) (F z) ≤ q * dist y z) :
    ∃ y ∈ Metric.closedBall x R, F y = y := by
  let B := Metric.closedBall x R
  let : CompleteSpace B := Metric.isClosed_closedBall.completeSpace_coe
  let : Nonempty B := ⟨⟨x, by simpa [B, Metric.mem_closedBall] using hR⟩⟩
  let f : B → B := fun y => ⟨F y, hm y y.property⟩
  obtain ⟨y, hy, _, _⟩ := QBI.contraction_fixed_point f hq hq1
    (fun y z => hc y y.property z z.property)
  exact ⟨y, y.property, congrArg Subtype.val hy⟩

/-- Exact finite-regularity separation of the state contribution. -/
theorem finite_trace_injective {I : Type*} [Fintype I] [DecidableEq I]
    (k : I → ℝ) (hk : Function.Injective k) (U : I → ℕ → ℝ → ℝ)
    (V D a A : ℝ → ℝ) (m : ℝ) (hm : m ≠ 0)
    (s : Set ℝ) (hs : IsOpen s) (hz : 0 ∈ s)
    (ha : ∀ t ∈ s, a t ≠ 0)
    (hd : ∀ i j t, j < 3 → t ∈ s → HasDerivAt (U i j) (U i (j+1) t) t)
    (he : ∀ i t, t ∈ s → U i 3 t = -4*(k i+V t)*U i 1 t-2*D t*U i 0 t)
    (h0 : ∀ i, U i 0 0 = 1) (h2 : ∀ i, U i 2 0 = -2*k i-2*V 0)
    (hc : ∀ f : ℝ → ℝ, (∀ t ∈ s, HasDerivAt f 0 t) → f 0 = 0 → ∀ t ∈ s, f t = 0)
    (w v : I → ℝ)
    (ht : ∀ t ∈ s, A t - m^2/(a t)^2 * (∑ i, w i * U i 0 t) =
      A t - m^2/(a t)^2 * (∑ i, v i * U i 0 t)) : w = v := by
  have h := QBIR27.finite_regular_separation k (fun i => w i-v i) hk U V D s hs hz hd he h0 h2 hc
  have hh : ∀ t ∈ s, QBIR27.moment k (fun i => w i-v i) U 0 0 t = 0 := by
    intro t hts
    have e := ht t hts
    have hn : m^2/(a t)^2 ≠ 0 := div_ne_zero (pow_ne_zero _ hm) (pow_ne_zero _ (ha t hts))
    have ee : (m^2/(a t)^2)*((∑ i, w i*U i 0 t)-(∑ i, v i*U i 0 t)) = 0 := by linarith
    have ez := (mul_eq_zero.mp ee).resolve_left hn
    simpa [QBIR27.moment, sub_mul, Finset.sum_sub_distrib] using ez
  have hzero := h hh
  funext i
  have e := congrFun hzero i
  exact sub_eq_zero.mp e

end QBIR28

#print axioms QBIR28.weighted_square_bound
#print axioms QBIR28.weighted_square_difference
#print axioms QBIR28.common_time
#print axioms QBIR28.perturbation_lipschitz
#print axioms QBIR28.ball_invariant
#print axioms QBIR28.closed_ball_fixed_point
#print axioms QBIR28.finite_trace_injective


namespace QBIR29
open Set Filter
open scoped Topology BigOperators

/-- On a convex open interval, a vanishing derivative fixes the value
    everywhere. Connectedness is essential; openness alone is insufficient. -/
theorem interval_constant (s : Set ℝ) (hs : Convex ℝ s) (hz : 0 ∈ s)
    (f : ℝ → ℝ) (hf : ∀ t ∈ s, HasDerivAt f 0 t) (h0 : f 0 = 0) :
    ∀ t ∈ s, f t = 0 := by
  intro t ht
  have aux : ∀ x y : ℝ, x ∈ s → y ∈ s → x ≤ y → f y = f x := by
    intro x y hx hy hxy
    have hi : Icc x y ⊆ s := hs.ordConnected.out hx hy
    have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := f)
      (f' := fun _ => 0) (C := 0) (a := x) (b := y)
      (fun u hu => (hf u (hi hu)).hasDerivWithinAt)
      (fun u _ => by simp) y ⟨hxy, le_rfl⟩
    have hn : ‖f y - f x‖ = 0 := le_antisymm (by simpa using h) (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp hn)
  rcases le_total 0 t with h | h
  · exact (aux 0 t hz ht h).trans h0
  · exact (aux t 0 ht hz h).symm.trans h0

/-- Finite regularity separation on an open interval without a postulated
    local constancy principle. -/
theorem interval_separation {I : Type*} [Fintype I] [DecidableEq I]
    (k c : I → ℝ) (hk : Function.Injective k) (U : I → ℕ → ℝ → ℝ)
    (V D : ℝ → ℝ) (s : Set ℝ) (hs : IsOpen s) (hv : Convex ℝ s) (hz : 0 ∈ s)
    (hd : ∀ i j t, j < 3 → t ∈ s → HasDerivAt (U i j) (U i (j+1) t) t)
    (he : ∀ i t, t ∈ s → U i 3 t = -4*(k i+V t)*U i 1 t-2*D t*U i 0 t)
    (h0 : ∀ i, U i 0 0 = 1) (h2 : ∀ i, U i 2 0 = -2*k i-2*V 0)
    (hm : ∀ t ∈ s, QBIR27.moment k c U 0 0 t = 0) : c = 0 :=
  QBIR27.finite_regular_separation k c hk U V D s hs hz hd he h0 h2
    (fun f hf h => interval_constant s hv hz f hf h) hm

/-- The same closure for the physical trace channel. -/
theorem interval_trace_injective {I : Type*} [Fintype I] [DecidableEq I]
    (k : I → ℝ) (hk : Function.Injective k) (U : I → ℕ → ℝ → ℝ)
    (V D a A : ℝ → ℝ) (m : ℝ) (hm : m ≠ 0)
    (s : Set ℝ) (hs : IsOpen s) (hv : Convex ℝ s) (hz : 0 ∈ s)
    (ha : ∀ t ∈ s, a t ≠ 0)
    (hd : ∀ i j t, j < 3 → t ∈ s → HasDerivAt (U i j) (U i (j+1) t) t)
    (he : ∀ i t, t ∈ s → U i 3 t = -4*(k i+V t)*U i 1 t-2*D t*U i 0 t)
    (h0 : ∀ i, U i 0 0 = 1) (h2 : ∀ i, U i 2 0 = -2*k i-2*V 0)
    (w v : I → ℝ)
    (ht : ∀ t ∈ s, A t - m^2/(a t)^2 * (∑ i, w i * U i 0 t) =
      A t - m^2/(a t)^2 * (∑ i, v i * U i 0 t)) : w = v :=
  QBIR28.finite_trace_injective k hk U V D a A m hm s hs hz ha hd he h0 h2
    (fun f hf h => interval_constant s hv hz f hf h) w v ht

/-- Uniform existence, uniqueness and separation on a common closed ball.
    The physical self-map and contraction estimates remain explicit inputs. -/
theorem common_injective_fixed_points {P G : Type*} [MetricSpace G] [CompleteSpace G]
    (F : P → G → G) (x : G) (R q : ℝ) (hR : 0 ≤ R) (hq : 0 ≤ q) (hq1 : q < 1)
    (hm : ∀ p y, y ∈ Metric.closedBall x R → F p y ∈ Metric.closedBall x R)
    (hc : ∀ p y z, y ∈ Metric.closedBall x R → z ∈ Metric.closedBall x R →
      dist (F p y) (F p z) ≤ q * dist y z)
    (hs : ∀ p r y, y ∈ Metric.closedBall x R → F p y = y → F r y = y → p = r) :
    ∃ A : P → G, Function.Injective A ∧
      ∀ p, A p ∈ Metric.closedBall x R ∧ F p (A p) = A p ∧
        ∀ y ∈ Metric.closedBall x R, F p y = y → y = A p := by
  have ex : ∀ p, ∃ y ∈ Metric.closedBall x R, F p y = y := fun p =>
    QBIR28.closed_ball_fixed_point (F p) x R q hR hq hq1 (hm p) (fun y hy z hz => hc p y z hy hz)
  choose A hA hF using ex
  refine ⟨A, ?_, ?_⟩
  · intro p r e
    exact hs p r (A p) (hA p) (hF p) (by rw [e]; exact hF r)
  · intro p
    refine ⟨hA p, hF p, ?_⟩
    intro y hy hfy
    have h := hc p y (A p) hy (hA p)
    rw [hfy, hF p] at h
    have hz : dist y (A p) = 0 := by
      by_contra hn
      have hp : 0 < dist y (A p) := lt_of_le_of_ne dist_nonneg (Ne.symm hn)
      have hh := mul_pos (sub_pos.mpr hq1) hp
      nlinarith
    exact dist_eq_zero.mp hz

end QBIR29

#print axioms QBIR29.interval_constant
#print axioms QBIR29.interval_separation
#print axioms QBIR29.interval_trace_injective
#print axioms QBIR29.common_injective_fixed_points


namespace QBIR30
open Set

/-- Uniform parameter stability on the actual invariant ball, not on the
    entire ambient geometry space. -/
theorem ball_parameter_stability {P G : Type*} [MetricSpace P] [MetricSpace G]
    (F : P → G → G) (A : P → G) (x : G) (R q L : ℝ) (hq : q < 1)
    (hA : ∀ p, A p ∈ Metric.closedBall x R) (hf : ∀ p, F p (A p) = A p)
    (hc : ∀ p y z, y ∈ Metric.closedBall x R → z ∈ Metric.closedBall x R →
      dist (F p y) (F p z) ≤ q * dist y z)
    (hp : ∀ p r y, y ∈ Metric.closedBall x R → dist (F p y) (F r y) ≤ L * dist p r)
    (p r : P) : dist (A p) (A r) ≤ (L / (1-q)) * dist p r := by
  have h : dist (A p) (A r) ≤ q * dist (A p) (A r) + L * dist p r := calc
    dist (A p) (A r) = dist (F p (A p)) (F r (A r)) := by rw [hf p, hf r]
    _ ≤ dist (F p (A p)) (F p (A r)) + dist (F p (A r)) (F r (A r)) := dist_triangle _ _ _
    _ ≤ _ := add_le_add (hc p _ _ (hA p) (hA r)) (hp p r _ (hA r))
  calc
    _ ≤ (L * dist p r) / (1-q) := (le_div_iff₀ (sub_pos.mpr hq)).2 (by linarith)
    _ = _ := by ring

/-- A common invariant ball supports a continuous injective solution family. -/
theorem continuous_ball_family {P G : Type*} [MetricSpace P] [MetricSpace G] [CompleteSpace G]
    (F : P → G → G) (x : G) (R q L : ℝ) (hR : 0 ≤ R) (hq : 0 ≤ q)
    (hq1 : q < 1) (hL : 0 ≤ L)
    (hm : ∀ p y, y ∈ Metric.closedBall x R → F p y ∈ Metric.closedBall x R)
    (hc : ∀ p y z, y ∈ Metric.closedBall x R → z ∈ Metric.closedBall x R →
      dist (F p y) (F p z) ≤ q * dist y z)
    (hp : ∀ p r y, y ∈ Metric.closedBall x R → dist (F p y) (F r y) ≤ L * dist p r)
    (hs : ∀ p r y, y ∈ Metric.closedBall x R → F p y = y → F r y = y → p = r) :
    ∃ A : P → G, Continuous A ∧ Function.Injective A ∧
      ∀ p, A p ∈ Metric.closedBall x R ∧ F p (A p) = A p := by
  obtain ⟨A, hi, hA⟩ := QBIR29.common_injective_fixed_points F x R q hR hq hq1 hm hc hs
  have hl : LipschitzWith (⟨L/(1-q), div_nonneg hL (sub_nonneg.mpr hq1.le)⟩ : NNReal) A := by
    apply LipschitzWith.of_dist_le_mul
    exact ball_parameter_stability F A x R q L hq1 (fun p => (hA p).1)
      (fun p => (hA p).2.1) hc hp
  exact ⟨A, hl.continuous, hi, fun p => ⟨(hA p).1, (hA p).2.1⟩⟩

end QBIR30

#print axioms QBIR30.ball_parameter_stability
#print axioms QBIR30.continuous_ball_family

namespace QBIR31
open Filter Set
open scoped BigOperators Topology

/-- A pointwise limit of uniformly Lipschitz renormalized cutoffs retains
    the same bound. No interchange of differentiation and limits is used. -/
theorem cutoff_lipschitz {G : Type*} [MetricSpace G] (S : Set G)
    (F : ℕ → G → ℝ) (f : G → ℝ) (L : ℝ)
    (ht : ∀ a ∈ S, Tendsto (fun n => F n a) atTop (𝓝 (f a)))
    (hb : ∀ n a b, a ∈ S → b ∈ S → |F n a - F n b| ≤ L * dist a b)
    (a b : G) (ha : a ∈ S) (hb' : b ∈ S) :
    |f a - f b| ≤ L * dist a b := by
  exact le_of_tendsto ((ht a ha).sub (ht b hb')).abs
    (Filter.Eventually.of_forall fun n => hb n a b ha hb')

/-- The same limit argument preserves a uniform bound on the source. -/
theorem cutoff_bounded {G : Type*} (S : Set G) (F : ℕ → G → ℝ)
    (f : G → ℝ) (B : ℝ)
    (ht : ∀ a ∈ S, Tendsto (fun n => F n a) atTop (𝓝 (f a)))
    (hb : ∀ n a, a ∈ S → |F n a| ≤ B) (a : G) (ha : a ∈ S) : |f a| ≤ B := by
  exact le_of_tendsto (ht a ha).abs (Filter.Eventually.of_forall fun n => hb n a ha)

/-- State-independent subtractions cancel before taking the cutoff limit. -/
theorem cutoff_difference (F G C : ℕ → ℝ) (f g d : ℝ)
    (hf : Tendsto (fun n => F n - C n) atTop (𝓝 f))
    (hg : Tendsto (fun n => G n - C n) atTop (𝓝 g))
    (hd : Tendsto (fun n => F n - G n) atTop (𝓝 d)) : f - g = d := by
  have h := hf.sub hg
  have he : (fun n => (F n - C n) - (G n - C n)) = (fun n => F n - G n) := by
    funext n
    ring
  rw [he] at h
  exact tendsto_nhds_unique h hd

/-- Finite changes of occupation weights have an explicit source bound. -/
theorem weight_source_bound {I : Type*} [Fintype I] (w v q : I → ℝ) (Q : ℝ)
    (hq : ∀ i, |q i| ≤ Q) :
    |(∑ i, w i * q i ^ 2) - ∑ i, v i * q i ^ 2| ≤ (∑ i, |w i - v i|) * Q ^ 2 := by
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  calc
    _ ≤ ∑ i, |w i * q i ^ 2 - v i * q i ^ 2| := by
      apply Finset.abs_sum_le_sum_abs
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      rw [← sub_mul, abs_mul, abs_of_nonneg (sq_nonneg (q i))]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      have h := abs_le.mp (hq i)
      nlinarith [mul_nonneg (sub_nonneg.mpr h.2) (show 0 ≤ Q + q i by linarith)]

end QBIR31

#print axioms QBIR31.cutoff_lipschitz
#print axioms QBIR31.cutoff_bounded
#print axioms QBIR31.cutoff_difference
#print axioms QBIR31.weight_source_bound


namespace QBIR32
open scoped BigOperators

/- Transfer of FHT shell majorant lemmas (uploaded FHT source, lines 110503 ff.).
   These are discrete shell estimates, not a flat-space spectral integral. -/
theorem deg_le (n : ℕ) : ((n : ℝ) + 1) * ((n : ℝ) + 2) ≤ ((n : ℝ) + 3 / 2) ^ 2 := by
  have e : ((n : ℝ) + 3 / 2) ^ 2 - ((n : ℝ) + 1) * ((n : ℝ) + 2) = 1 / 4 := by ring
  linarith

theorem mode_term_le {C : ℝ} (f : ℕ → ℝ) (hf : ∀ n, |f n| ≤ C / ((n : ℝ) + 3 / 2) ^ 4) (n : ℕ) :
    ‖((n : ℝ) + 1) * ((n : ℝ) + 2) * f n‖ ≤ C / ((n : ℝ) + 1) ^ 2 := by
  have hn := Nat.cast_nonneg (α := ℝ) n
  have hk : 0 < (n : ℝ) + 3 / 2 := by linarith
  have ha : 0 < (n : ℝ) + 1 := by linarith
  have hdeg : 0 ≤ ((n : ℝ) + 1) * ((n : ℝ) + 2) := by positivity
  have hC : 0 ≤ C := by
    by_contra hnot
    have hneg := not_le.1 hnot
    have h1 : C / ((n : ℝ) + 3 / 2) ^ 4 < 0 := div_neg_of_neg_of_pos hneg (by positivity)
    linarith [abs_nonneg (f n), hf n]
  have hq : 0 ≤ C / ((n : ℝ) + 3 / 2) ^ 4 := div_nonneg hC (by positivity)
  have e : ((n : ℝ) + 3 / 2) ^ 2 * (C / ((n : ℝ) + 3 / 2) ^ 4) = C / ((n : ℝ) + 3 / 2) ^ 2 := by
    rw [← mul_div_assoc, div_eq_div_iff (by positivity) (by positivity)]
    ring
  have hsq : ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 3 / 2) ^ 2 := by nlinarith
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hdeg]
  calc ((n : ℝ) + 1) * ((n : ℝ) + 2) * |f n|
      ≤ ((n : ℝ) + 1) * ((n : ℝ) + 2) * (C / ((n : ℝ) + 3 / 2) ^ 4) :=
        mul_le_mul_of_nonneg_left (hf n) hdeg
    _ ≤ ((n : ℝ) + 3 / 2) ^ 2 * (C / ((n : ℝ) + 3 / 2) ^ 4) :=
        mul_le_mul_of_nonneg_right (deg_le n) hq
    _ = C / ((n : ℝ) + 3 / 2) ^ 2 := e
    _ ≤ C / ((n : ℝ) + 1) ^ 2 := div_le_div_of_nonneg_left hC (by positivity) hsq

theorem inv_sq_summable (C : ℝ) : Summable (fun n : ℕ => C / ((n : ℝ) + 1) ^ 2) := by
  have h : Summable (fun j : ℕ => 1 / (j : ℝ) ^ 2) := Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hs := ((summable_nat_add_iff 1).2 h).mul_left C
  refine hs.congr (fun n => ?_)
  simp only [Nat.cast_add, Nat.cast_one]
  ring

theorem mode_summable {C : ℝ} (f : ℕ → ℝ) (hf : ∀ n, |f n| ≤ C / ((n : ℝ) + 3 / 2) ^ 4) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) * ((n : ℝ) + 2) * f n) :=
  Summable.of_norm_bounded (inv_sq_summable C) (mode_term_le f hf)

theorem mode_sum_bound {C : ℝ} (f : ℕ → ℝ) (hf : ∀ n, |f n| ≤ C / ((n : ℝ) + 3 / 2) ^ 4) :
    |∑' n : ℕ, ((n : ℝ) + 1) * ((n : ℝ) + 2) * f n| ≤ C * ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 2 := by
  have hs := (mode_summable f hf).norm
  have hle : ∑' n : ℕ, ‖((n : ℝ) + 1) * ((n : ℝ) + 2) * f n‖ ≤
      ∑' n : ℕ, C / ((n : ℝ) + 1) ^ 2 :=
    Summable.tsum_le_tsum (mode_term_le f hf) hs (inv_sq_summable C)
  have e : ∑' n : ℕ, C / ((n : ℝ) + 1) ^ 2 = C * ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 2 := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n => ?_
    ring
  rw [← Real.norm_eq_abs, ← e]
  exact (norm_tsum_le_tsum_norm hs).trans hle


/-- A scalar oscillator WKB residual: exact algebra before any asymptotic estimate.
    W is a positive trial frequency, W1 and W2 its first two jets. -/
theorem wkb_residual (W W1 W2 k V : ℝ) (hW : W ≠ 0) :
    k^2 + V - W^2 - W2 / (2*W) + 3*W1^2 / (4*W^2) =
      (4*W^2*(k^2+V-W^2)-2*W*W2+3*W1^2)/(4*W^2) := by
  field_simp; ring

/-- Summable geometric difference from the same fourth-order shell estimate. -/
theorem mode_source_lipschitz {G : Type*} [MetricSpace G] (f : G → ℕ → ℝ) (C : ℝ)
    (a b : G) (ha : ∀ n, |f a n| ≤ C / ((n : ℝ)+3/2)^4)
    (hb : ∀ n, |f b n| ≤ C / ((n : ℝ)+3/2)^4)
    (hd : ∀ n, |f a n-f b n| ≤ (C*dist a b) / ((n : ℝ)+3/2)^4) :
    |(∑' n : ℕ, ((n : ℝ)+1)*((n : ℝ)+2)*f a n) -
      (∑' n : ℕ, ((n : ℝ)+1)*((n : ℝ)+2)*f b n)| ≤
      (C*dist a b) * ∑' n : ℕ, 1/((n : ℝ)+1)^2 := by
  rw [← (mode_summable _ ha).tsum_sub (mode_summable _ hb)]
  have he : (fun n : ℕ => ((n : ℝ)+1)*((n : ℝ)+2)*f a n -
      ((n : ℝ)+1)*((n : ℝ)+2)*f b n) =
      (fun n : ℕ => ((n : ℝ)+1)*((n : ℝ)+2)*(f a n-f b n)) := by
    funext n
    ring
  rw [he]
  exact mode_sum_bound _ hd

end QBIR32

#print axioms QBIR32.deg_le
#print axioms QBIR32.mode_term_le
#print axioms QBIR32.inv_sq_summable
#print axioms QBIR32.mode_summable
#print axioms QBIR32.mode_sum_bound
#print axioms QBIR32.wkb_residual
#print axioms QBIR32.mode_source_lipschitz


namespace QBIR33
open scoped BigOperators

/-- Radial density converts a fourth-order remainder to an inverse-square bound. -/
theorem radial_majorant (k C r : ℝ) (hk : 0 < k) (hr : |r| ≤ C / k^4) :
    |k^2*r| ≤ C/k^2 := by
  rw [abs_mul, abs_of_nonneg (sq_nonneg k)]
  calc
    _ ≤ k^2 * (C/k^4) := mul_le_mul_of_nonneg_left hr (sq_nonneg k)
    _ = _ := by
      rw [← mul_div_assoc, div_eq_div_iff (by positivity) (by positivity)]
      ring

/-- A unit radial shell above n+1 has a uniform inverse-square majorant. -/
theorem radial_shell_majorant (n : ℕ) (k C r : ℝ) (hC : 0 ≤ C)
    (hk : (n : ℝ)+1 ≤ k) (hr : |r| ≤ C/k^4) :
    |k^2*r| ≤ C/((n : ℝ)+1)^2 := by
  have hn : 0 < (n : ℝ)+1 := by positivity
  have hk' : 0 < k := lt_of_lt_of_le hn hk
  have hs : ((n : ℝ)+1)^2 ≤ k^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hk) (show 0 ≤ k+((n : ℝ)+1) by linarith)]
  exact (radial_majorant k C r hk' hr).trans
    (div_le_div_of_nonneg_left hC (by positivity) hs)

/-- Shell contributions are summable once their unit-interval integral bounds
    have been established. This does not assert the integral decomposition. -/
theorem radial_shell_summable (S : ℕ → ℝ) (C : ℝ)
    (hS : ∀ n, |S n| ≤ C/((n : ℝ)+1)^2) : Summable S := by
  apply Summable.of_norm_bounded (QBIR32.inv_sq_summable C)
  intro n
  simpa only [Real.norm_eq_abs] using hS n

/-- Quantitative control of the sum of radial shell contributions. -/
theorem radial_shell_sum_bound (S : ℕ → ℝ) (C : ℝ)
    (hS : ∀ n, |S n| ≤ C/((n : ℝ)+1)^2) :
    |∑' n, S n| ≤ ∑' n : ℕ, C/((n : ℝ)+1)^2 := by
  have hs := (radial_shell_summable S C hS).norm
  rw [← Real.norm_eq_abs]
  apply (norm_tsum_le_tsum_norm hs).trans
  apply Summable.tsum_le_tsum _ hs (QBIR32.inv_sq_summable C)
  intro n
  simpa only [Real.norm_eq_abs] using hS n

/-- Radial shell differences preserve the geometric Lipschitz bound. -/
theorem radial_shell_difference {G : Type*} [MetricSpace G] (S : G → ℕ → ℝ)
    (C : ℝ) (a b : G)
    (ha : ∀ n, |S a n| ≤ C/((n : ℝ)+1)^2)
    (hb : ∀ n, |S b n| ≤ C/((n : ℝ)+1)^2)
    (hd : ∀ n, |S a n-S b n| ≤ (C*dist a b)/((n : ℝ)+1)^2) :
    |(∑' n, S a n)-(∑' n, S b n)| ≤
      ∑' n : ℕ, (C*dist a b)/((n : ℝ)+1)^2 := by
  rw [← (radial_shell_summable _ C ha).tsum_sub (radial_shell_summable _ C hb)]
  exact radial_shell_sum_bound _ _ hd

end QBIR33

#print axioms QBIR33.radial_majorant
#print axioms QBIR33.radial_shell_majorant
#print axioms QBIR33.radial_shell_summable
#print axioms QBIR33.radial_shell_sum_bound
#print axioms QBIR33.radial_shell_difference

namespace QBIR34
open Set MeasureTheory Filter
open scoped BigOperators

/-- Actual unit-shell integral, rather than an assumed shell bound. -/
def shell (r : ℝ → ℝ) (n : ℕ) : ℝ :=
  ∫ k in ((n : ℝ)+1)..((n : ℝ)+2), k^2*r k

theorem shell_bound (r : ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hr : ∀ k ≥ 1, |r k| ≤ C/k^4) (n : ℕ) :
    |shell r n| ≤ C/((n : ℝ)+1)^2 := by
  have hab : (n : ℝ)+1 ≤ (n : ℝ)+2 := by linarith
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (n : ℝ)+1) (b := (n : ℝ)+2) (f := fun k : ℝ => k^2*r k)
    (C := C/((n : ℝ)+1)^2) (fun k hk => by
      rw [Set.uIoc_of_le hab] at hk
      have hk1 : 1 ≤ k := by linarith [hk.1, Nat.cast_nonneg (α := ℝ) n]
      rw [Real.norm_eq_abs]
      exact QBIR33.radial_shell_majorant n k C (r k) hC hk.1.le (hr k hk1))
  rw [show (n : ℝ)+2-((n : ℝ)+1) = 1 by ring, abs_one, mul_one, Real.norm_eq_abs] at h
  exact h

theorem shell_summable (r : ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hr : ∀ k ≥ 1, |r k| ≤ C/k^4) : Summable (shell r) :=
  QBIR33.radial_shell_summable _ _ (shell_bound r C hC hr)

theorem shell_sub (r s : ℝ → ℝ) (hr : Continuous r) (hs : Continuous s) (n : ℕ) :
    shell r n - shell s n = shell (fun k => r k-s k) n := by
  unfold shell
  have h1 : Continuous (fun k : ℝ => k^2*r k) := (continuous_id.pow 2).mul hr
  have h2 : Continuous (fun k : ℝ => k^2*s k) := (continuous_id.pow 2).mul hs
  rw [← intervalIntegral.integral_sub (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro k _
  ring

theorem shell_lipschitz {G : Type*} [MetricSpace G] (r : G → ℝ → ℝ) (C : ℝ)
    (hC : 0 ≤ C) (hc : ∀ a, Continuous (r a))
    (hr : ∀ a k, 1 ≤ k → |r a k| ≤ C/k^4)
    (hd : ∀ a b k, 1 ≤ k → |r a k-r b k| ≤ (C*dist a b)/k^4)
    (a b : G) :
    |(∑' n, shell (r a) n)-(∑' n, shell (r b) n)| ≤
      ∑' n : ℕ, (C*dist a b)/((n : ℝ)+1)^2 := by
  apply QBIR33.radial_shell_difference (fun a => shell (r a)) C a b
  · exact shell_bound _ C hC (hr a)
  · exact shell_bound _ C hC (hr b)
  · intro n
    rw [shell_sub _ _ (hc a) (hc b)]
    exact shell_bound _ _ (mul_nonneg hC dist_nonneg) (hd a b) n

/-- Finite radial cutoff is exactly the sum of its unit shells. -/
theorem cutoff_shells (r : ℝ → ℝ) (hr : Continuous r) (N : ℕ) :
    (∫ k in (1 : ℝ)..((N : ℝ)+1), k^2*r k) = ∑ n ∈ Finset.range N, shell r n := by
  have hc : Continuous (fun k : ℝ => k^2*r k) := (continuous_id.pow 2).mul hr
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ← ih]
    unfold shell
    rw [intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
    congr 1
    push_cast
    ring

end QBIR34

#print axioms QBIR34.shell_bound
#print axioms QBIR34.shell_summable
#print axioms QBIR34.shell_sub
#print axioms QBIR34.shell_lipschitz
#print axioms QBIR34.cutoff_shells

namespace QBIR35

/-- Second adiabatic correction to the squared instantaneous frequency. -/
def correction (B B1 B2 : ℝ) : ℝ := -B2/(4*B)+5*B1^2/(16*B^2)

/-- The instantaneous frequency residual expressed through squared-frequency jets. -/
theorem instantaneous_residual (W W1 W2 B B1 B2 : ℝ)
    (hW : W ≠ 0) (hB : B = W^2) (h1 : B1 = 2*W*W1)
    (h2 : B2 = 2*W1^2+2*W*W2) :
    -W2/(2*W)+3*W1^2/(4*W^2) = correction B B1 B2 := by
  subst B
  subst B1
  subst B2
  unfold correction
  field_simp; ring

/-- Exact difference of reciprocal squared frequencies. -/
theorem reciprocal_difference (B D : ℝ) (hB : B ≠ 0) (hD : D ≠ 0) :
    1/B-1/D = (D-B)/(B*D) := by
  field_simp

/-- Quantitative inverse-frequency stability at a common spectral lower bound. -/
theorem reciprocal_stability (B D k : ℝ) (hk : 0 < k)
    (hB : k^2 ≤ B) (hD : k^2 ≤ D) :
    |1/B-1/D| ≤ |D-B|/k^4 := by
  have hb : 0 < B := lt_of_lt_of_le (by positivity) hB
  have hd : 0 < D := lt_of_lt_of_le (by positivity) hD
  rw [reciprocal_difference B D hb.ne' hd.ne', abs_div, abs_of_pos (mul_pos hb hd)]
  apply div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
  calc
    k^4 = k^2*k^2 := by ring
    _ ≤ B*D := mul_le_mul hB hD (sq_nonneg k) hb.le

/-- Exact cancellation of the leading instantaneous residual by the second
    adiabatic correction. Remaining terms involve differences of jets. -/
theorem corrected_residual (W W1 W2 B B1 B2 D D1 D2 : ℝ)
    (hW : W ≠ 0) (hB : B = W^2) (h1 : B1 = 2*W*W1)
    (h2 : B2 = 2*W1^2+2*W*W2) (hD : D = B-correction D D1 D2) :
    D-W^2-W2/(2*W)+3*W1^2/(4*W^2) =
      correction B B1 B2-correction D D1 D2 := by
  have h := instantaneous_residual W W1 W2 B B1 B2 hW hB h1 h2
  calc
    D-W^2-W2/(2*W)+3*W1^2/(4*W^2) =
        (D-B)+(-W2/(2*W)+3*W1^2/(4*W^2)) := by rw [hB]; ring
    _ = correction B B1 B2-correction D D1 D2 := by
      rw [h]
      have he : D-B = -correction D D1 D2 := by
        calc
          D-B = (B-correction D D1 D2)-B := congrArg (fun x : ℝ => x-B) hD
          _ = _ := by ring
      rw [he]
      ring

end QBIR35

#print axioms QBIR35.instantaneous_residual
#print axioms QBIR35.reciprocal_difference
#print axioms QBIR35.reciprocal_stability
#print axioms QBIR35.corrected_residual

namespace QBIR36

/-- Difference of the second derivative contribution, with the denominator
    variation separated from the numerator variation. -/
theorem quotient_split (B D X Y : ℝ) (hB : B ≠ 0) (hD : D ≠ 0) :
    X/B-Y/D = (X-Y)/B+Y*(1/B-1/D) := by
  field_simp; ring

/-- Fourth-order decay of the squared inverse frequency. -/
theorem inverse_square_bound (B k : ℝ) (hk : 0 < k) (hB : k^2 ≤ B) :
    1/B^2 ≤ 1/k^4 := by
  have hb : 0 < B := lt_of_lt_of_le (by positivity) hB
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  calc
    k^4 = k^2*k^2 := by ring
    _ ≤ B*B := mul_le_mul hB hB (sq_nonneg k) hb.le
    _ = B^2 := by ring

/-- Exact split of the squared-frequency correction. -/
theorem correction_split (B B1 B2 D D1 D2 : ℝ) (hB : B ≠ 0) (hD : D ≠ 0) :
    QBIR35.correction B B1 B2-QBIR35.correction D D1 D2 =
      -(B2-D2)/(4*B)-D2*(1/B-1/D)/4+
      5*(B1^2-D1^2)/(16*B^2)+5*D1^2*(1/B^2-1/D^2)/16 := by
  unfold QBIR35.correction
  field_simp; ring

/-- The leading numerator variation is itself fourth order if its
    second jet difference has second-order decay. -/
theorem second_jet_bound (B X k C : ℝ) (hk : 0 < k) (hB : k^2 ≤ B)
    (hC : 0 ≤ C) (hX : |X| ≤ C/k^2) : |X/B| ≤ C/k^4 := by
  have hb : 0 < B := lt_of_lt_of_le (by positivity) hB
  rw [abs_div, abs_of_pos hb]
  calc
    |X|/B ≤ (C/k^2)/B := div_le_div_of_nonneg_right hX hb.le
    _ ≤ (C/k^2)/k^2 := div_le_div_of_nonneg_left (by positivity) (by positivity) hB
    _ = C/k^4 := by ring

end QBIR36

#print axioms QBIR36.quotient_split
#print axioms QBIR36.inverse_square_bound
#print axioms QBIR36.correction_split
#print axioms QBIR36.second_jet_bound
