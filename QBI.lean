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

/-- Reconstruction of the full source transfers separation to the geometry. -/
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
      have ht := Finset.sum_erase_add _ _ hm (f := t)
      have hs := Finset.sum_erase_add _ _ hm (f := s)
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
