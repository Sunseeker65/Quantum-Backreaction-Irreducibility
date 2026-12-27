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
