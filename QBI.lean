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

namespace QBIR37UV
open QBIR35 QBIR36 Filter MeasureTheory
open scoped Topology BigOperators

theorem abs_triangle (a b : ℝ) : |a+b| ≤ |a| + |b| := by
  simpa only [Real.norm_eq_abs] using norm_add_le a b

theorem abs_difference (a b : ℝ) : |a-b| ≤ |a| + |b| := by
  simpa only [Real.norm_eq_abs] using norm_sub_le a b

/-- Squared trial frequencies can lose half the uncorrected gap. -/
theorem half_gap (D B k : ℝ) (hd : k^2 ≤ D) (he : |D-B| ≤ k^2/2) : k^2 ≤ 2*B := by
  linarith [(abs_le.mp he).2]

theorem half_inverse (B D k : ℝ) (hk : 0 < k)
    (hb : k^2 ≤ 2*B) (hd : k^2 ≤ D) :
    |1/B-1/D| ≤ 2*|D-B|/k^4 := by
  have hp : 0 < k^2 := sq_pos_of_pos hk
  have hB : 0 < B := by linarith
  have hD := hp.trans_le hd
  rw [reciprocal_difference _ _ hB.ne' hD.ne', abs_div, abs_of_pos (mul_pos hB hD)]
  have hh : k^4 ≤ 2*(B*D) := by
    calc
      k^4 = k^2*k^2 := by ring
      _ ≤ (2*B)*D := mul_le_mul hb hd hp.le (hp.le.trans hb)
      _ = _ := by ring
  rw [div_le_div_iff₀ (mul_pos hB hD) (by positivity : 0 < k^4)]
  calc
    _ ≤ |D-B| * (2*(B*D)) := mul_le_mul_of_nonneg_left hh (abs_nonneg _)
    _ = _ := by ring

theorem quotient_decay (B D X Y k C H M : ℝ) (hk : 0 < k)
    (hb : k^2 ≤ 2*B) (hd : k^2 ≤ D)
    (hc : 0 ≤ C) (hx : |X-Y| ≤ C/k^2) (hy : |Y| ≤ H) (hm : |D-B| ≤ M) :
    |X/B-Y/D| ≤ (2*C+2*H*M)/k^4 := by
  have hp : 0 < k^2 := sq_pos_of_pos hk
  have hB : 0 < B := by linarith
  have hD := hp.trans_le hd
  have h₁ : |(X-Y)/B| ≤ 2*C/k^4 := by
    calc
      _ = |2*((X-Y)/(2*B))| := by
        field_simp
      _ = 2*|(X-Y)/(2*B)| := by rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
      _ ≤ 2*(C/k^4) := mul_le_mul_of_nonneg_left (second_jet_bound _ _ k C hk hb hc hx)
        (by norm_num)
      _ = _ := by ring
  have h₂ : |Y*(1/B-1/D)| ≤ 2*H*M/k^4 := by
    rw [abs_mul]
    calc
      _ ≤ H*(2*|D-B|/k^4) := mul_le_mul hy (half_inverse B D k hk hb hd)
        (abs_nonneg _) ((abs_nonneg _).trans hy)
      _ ≤ H*(2*M/k^4) := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by norm_num))
          (by positivity)) ((abs_nonneg _).trans hy)
      _ = _ := by ring
  rw [quotient_split _ _ _ _ hB.ne' hD.ne', add_div (2*C) (2*H*M)]
  exact (abs_triangle _ _).trans (add_le_add h₁ h₂)

theorem square_decay (B X k P : ℝ) (hk : 0 < k)
    (hb : k^2 ≤ 2*B) (hx : |X| ≤ P) : |X^2/B^2| ≤ 4*P^2/k^4 := by
  have h₁ : X^2 ≤ P^2 := by
    have h := abs_le.mp hx
    nlinarith [mul_nonneg (sub_nonneg.mpr h.2) (show 0 ≤ P+X by linarith [h.1])]
  rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))]
  calc
    _ = 4*X^2*(1/(2*B)^2) := by
      rw [mul_pow]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ ≤ 4*P^2*(1/k^4) := mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by norm_num))
      (inverse_square_bound _ k hk hb) (by positivity) (by positivity)
    _ = _ := by ring

def majorant (C H M P Q : ℝ) := (2*C+2*H*M)/4+5*(4*P^2+4*Q^2)/16

/-- A fourth-order majorant for the full correction difference. No first
jet difference estimate is required, only bounds on each first jet. -/
theorem correction_decay (B B1 B2 D D1 D2 k C H M P Q : ℝ)
    (hk : 0 < k) (hb : k^2 ≤ 2*B) (hd : k^2 ≤ D) (hc : 0 ≤ C)
    (hx : |B2-D2| ≤ C/k^2) (hy : |D2| ≤ H) (hm : |D-B| ≤ M)
    (hp : |B1| ≤ P) (hq : |D1| ≤ Q) :
    |correction B B1 B2-correction D D1 D2| ≤ majorant C H M P Q/k^4 := by
  have hd' : k^2 ≤ 2*D := by linarith [sq_nonneg k]
  have h₁ := quotient_decay _ _ _ _ _ _ _ _ hk hb hd hc hx hy hm
  have h₂ := square_decay _ _ _ _ hk hb hp
  have h₃ := square_decay _ _ _ _ hk hd' hq
  have h₄ := (abs_difference (B1^2/B^2) (D1^2/D^2)).trans (add_le_add h₂ h₃)
  have he : correction B B1 B2-correction D D1 D2 =
      -(B2/B-D2/D)/4+5*(B1^2/B^2-D1^2/D^2)/16 := by
    unfold correction
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [he]
  refine (abs_triangle _ _).trans ?_
  rw [abs_div, abs_neg, abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<4),
    abs_of_pos (by norm_num : (0:ℝ)<5), abs_of_pos (by norm_num : (0:ℝ)<16)]
  calc
    _ ≤ ((2*C+2*H*M)/k^4)/4+5*(4*P^2/k^4+4*Q^2/k^4)/16 :=
      add_le_add (div_le_div_of_nonneg_right h₁ (by norm_num))
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₄ (by norm_num)) (by norm_num))
    _ = _ := by unfold majorant; ring

/-- The trial functions and their pointwise jet identities are explicit.
The second-jet difference estimate remains an analytic input. -/
structure Trial (r : ℝ → ℝ) (C H M P Q : ℝ) : Prop where
  hc : 0 ≤ C
  data : ∀ k ≥ (1 : ℝ), ∃ W W1 W2 B B1 B2 D D1 D2 : ℝ,
    r k = D-W^2-W2/(2*W)+3*W1^2/(4*W^2) ∧ W ≠ 0 ∧
    B = W^2 ∧ B1 = 2*W*W1 ∧ B2 = 2*W1^2+2*W*W2 ∧ D = B-correction D D1 D2 ∧
    k^2 ≤ 2*B ∧ k^2 ≤ D ∧ |B2-D2| ≤ C/k^2 ∧ |D2| ≤ H ∧ |D-B| ≤ M ∧
    |B1| ≤ P ∧ |D1| ≤ Q

variable {r : ℝ → ℝ} {C H M P Q : ℝ}

theorem Trial.decay (h : Trial r C H M P Q) (k : ℝ) (hk : 1 ≤ k) :
    |r k| ≤ majorant C H M P Q / k^4 := by
  obtain ⟨W,W1,W2,B,B1,B2,D,D1,D2,he,hw,hb,h₁,h₂,hd,hg,hkD,hx,hy,hm,hp,hq⟩ := h.data k hk
  rw [he, corrected_residual W W1 W2 B B1 B2 D D1 D2 hw hb h₁ h₂ hd]
  exact correction_decay _ _ _ _ _ _ k _ _ _ _ _ (zero_lt_one.trans_le hk)
    hg hkD h.hc hx hy hm hp hq

theorem Trial.nonneg (h : Trial r C H M P Q) : 0 ≤ majorant C H M P Q := by
  have ht := h.decay 1 le_rfl
  simpa only [one_pow, div_one] using (abs_nonneg _).trans ht

theorem Trial.summable (h : Trial r C H M P Q) : Summable (QBIR34.shell r) :=
  QBIR34.shell_summable r _ h.nonneg h.decay

theorem Trial.bound (h : Trial r C H M P Q) :
    |∑' n, QBIR34.shell r n| ≤ ∑' n : ℕ, majorant C H M P Q/((n : ℝ)+1)^2 :=
  QBIR33.radial_shell_sum_bound _ _ (QBIR34.shell_bound r _ h.nonneg h.decay)

theorem Trial.cutoff (h : Trial r C H M P Q) (hr : Continuous r) :
    Tendsto (fun N : ℕ => ∫ k in (1 : ℝ)..((N : ℝ)+1), k^2*r k)
      atTop (𝓝 (∑' n, QBIR34.shell r n)) := by
  simp_rw [QBIR34.cutoff_shells r hr]
  exact h.summable.hasSum.tendsto_sum_nat

end QBIR37UV

namespace QBIR37Jets
open QBIR35 QBIR37UV Filter
open scoped Topology

/-- Explicit derivatives of the adiabatic correction as functions of
the time jets of D, the uncorrected squared frequency. -/
def jetFirst (D a b c : ℝ) :=
  (-c/4)/D + (7/8*a*b)/D^2 - (5/8*a^3)/D^3

def second (D a b c d : ℝ) :=
  (-d/4)/D + (9/8*a*c + 7/8*b^2)/D^2 - (29/8*a^2*b)/D^3 + (15/8*a^4)/D^4

theorem correction_deriv (D a b : ℝ → ℝ) (c t : ℝ) (hd : D t ≠ 0)
    (h : HasDerivAt D (a t) t) (ha : HasDerivAt a (b t) t) (hb : HasDerivAt b c t) :
    HasDerivAt (fun s => correction (D s) (a s) (b s))
      (jetFirst (D t) (a t) (b t) c) t := by
  have h₁ := hb.neg.div (h.const_mul 4) (mul_ne_zero (by norm_num) hd)
  have h₂ := ((ha.pow 2).const_mul 5).div ((h.pow 2).const_mul 16)
    (mul_ne_zero (by norm_num) (pow_ne_zero 2 hd))
  have ht : HasDerivAt (fun s => correction (D s) (a s) (b s)) _ t := h₁.add h₂
  convert ht using 1
  norm_num [jetFirst, Pi.pow_apply, Pi.neg_apply]
  field_simp
  ring

theorem first_deriv (D a b c : ℝ → ℝ) (d t : ℝ) (hd : D t ≠ 0)
    (h : HasDerivAt D (a t) t) (ha : HasDerivAt a (b t) t)
    (hb : HasDerivAt b (c t) t) (hc : HasDerivAt c d t) :
    HasDerivAt (fun s => jetFirst (D s) (a s) (b s) (c s))
      (second (D t) (a t) (b t) (c t) d) t := by
  have h₁ := (hc.neg.div_const 4).div h hd
  have h₂ := ((ha.const_mul (7/8)).mul hb).div (h.pow 2) (pow_ne_zero 2 hd)
  have h₃ := ((ha.pow 3).const_mul (5/8)).div (h.pow 3) (pow_ne_zero 3 hd)
  have ht : HasDerivAt (fun s => jetFirst (D s) (a s) (b s) (c s)) _ t := (h₁.add h₂).sub h₃
  convert ht using 1
  norm_num [second, Pi.pow_apply, Pi.mul_apply, Pi.neg_apply]
  field_simp
  ring

/-- Majorants for D derivatives bounded by M, valid when k ≥ 1. -/
def Z (M : ℝ) := M/4 + 5/16*M^2
def Y (M : ℝ) := M/4 + 7/8*M*M + 5/8*M^3
def X (M : ℝ) := M/4 + (9/8*M*M + 7/8*M^2) + 29/8*M^2*M + 15/8*M^4

variable {D k M : ℝ}

theorem term_bound (hk : 1 ≤ k) (hd : k^2 ≤ D) (n : ℕ)
    {x A : ℝ} (hx : |x| ≤ A) : |x/D^(n+1)| ≤ A/k^2 := by
  have hk' : 1 ≤ k^2 := one_le_pow₀ hk
  have hd' := hk'.trans hd
  have hp : 0 < D := zero_lt_one.trans_le hd'
  have he : k^2 ≤ D^(n+1) := by
    rw [pow_succ]
    exact hd.trans (le_mul_of_one_le_left hp.le (one_le_pow₀ hd'))
  rw [abs_div, abs_of_pos (pow_pos hp _)]
  calc
    _ ≤ A / D^(n+1) := div_le_div_of_nonneg_right hx (pow_pos hp _).le
    _ ≤ A / k^2 := div_le_div_of_nonneg_left ((abs_nonneg x).trans hx)
      (zero_lt_one.trans_le hk') he

theorem sum_bound {x y A B : ℝ} (hx : |x| ≤ A/k^2) (hy : |y| ≤ B/k^2) :
    |x+y| ≤ (A+B)/k^2 := by
  rw [add_div]
  exact (abs_triangle _ _).trans (add_le_add hx hy)

theorem sub_bound {x y A B : ℝ} (hx : |x| ≤ A/k^2) (hy : |y| ≤ B/k^2) :
    |x-y| ≤ (A+B)/k^2 := by
  rw [add_div]
  exact (abs_difference _ _).trans (add_le_add hx hy)

theorem correction_bound (hk : 1 ≤ k) (hd : k^2 ≤ D) {a b : ℝ}
    (ha : |a| ≤ M) (hb : |b| ≤ M) : |correction D a b| ≤ Z M/k^2 := by
  have he : correction D a b = (-b/4)/D^1 + (5/16*a^2)/D^2 := by
    unfold correction
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [he]
  unfold Z
  apply sum_bound
  · apply term_bound hk hd 0
    rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0:ℝ)<4)]
    exact div_le_div_of_nonneg_right hb (by norm_num)
  · apply term_bound hk hd 1
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<5/16), abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ha _) (by norm_num)

theorem first_bound (hk : 1 ≤ k) (hd : k^2 ≤ D) {a b c : ℝ}
    (ha : |a| ≤ M) (hb : |b| ≤ M) (hc : |c| ≤ M) : |jetFirst D a b c| ≤ Y M/k^2 := by
  have hm : 0 ≤ M := (abs_nonneg _).trans ha
  unfold jetFirst Y
  apply sub_bound
  · apply sum_bound
    · rw [← pow_one D]
      apply term_bound hk hd 0
      rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0:ℝ)<4)]
      exact div_le_div_of_nonneg_right hc (by norm_num)
    · apply term_bound hk hd 1
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<7/8)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left ha (by norm_num)) hb (abs_nonneg _) (by positivity)
  · apply term_bound hk hd 2
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<5/8), abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ha _) (by norm_num)

theorem second_bound (hk : 1 ≤ k) (hd : k^2 ≤ D) {a b c d : ℝ}
    (ha : |a| ≤ M) (hb : |b| ≤ M) (hc : |c| ≤ M) (he : |d| ≤ M) :
    |second D a b c d| ≤ X M/k^2 := by
  have hm : 0 ≤ M := (abs_nonneg _).trans ha
  unfold second X
  apply sum_bound
  · apply sub_bound
    · apply sum_bound
      · rw [← pow_one D]
        apply term_bound hk hd 0
        rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0:ℝ)<4)]
        exact div_le_div_of_nonneg_right he (by norm_num)
      · apply term_bound hk hd 1
        refine (abs_triangle _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<9/8)]
          exact mul_le_mul (mul_le_mul_of_nonneg_left ha (by norm_num)) hc (abs_nonneg _)
            (by positivity)
        · rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<7/8), abs_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hb _) (by norm_num)
    · apply term_bound hk hd 2
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<29/8), abs_pow]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ha _)
        (by norm_num)) hb (abs_nonneg _) (by positivity)
  · apply term_bound hk hd 3
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<15/8), abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ha _) (by norm_num)

/-- Derive both corrected jet bounds and the frequency gap. -/
theorem corrected_bounds (hk : 1 ≤ k) (hd : k^2 ≤ D) (hg : 2*Z M ≤ k^2)
    {a b c d : ℝ} (ha : |a| ≤ M) (hb : |b| ≤ M) (hc : |c| ≤ M) (he : |d| ≤ M) :
    k^2 ≤ 2*(D+correction D a b) ∧ |D-(D+correction D a b)| ≤ Z M ∧
    |a+jetFirst D a b c| ≤ M+Y M ∧ |(b+second D a b c d)-b| ≤ X M/k^2 := by
  have hm : 0 ≤ M := (abs_nonneg _).trans ha
  have hk' : 1 ≤ k^2 := one_le_pow₀ hk
  have hZ : 0 ≤ Z M := by unfold Z; positivity
  have hY : 0 ≤ Y M := by unfold Y; positivity
  have hz : |D-(D+correction D a b)| ≤ Z M := by
    rw [show D-(D+correction D a b) = -correction D a b by ring, abs_neg]
    exact (correction_bound hk hd ha hb).trans (div_le_self hZ hk')
  refine ⟨half_gap _ _ _ hd (hz.trans (by linarith)), hz, ?_, ?_⟩
  · exact (abs_triangle _ _).trans (add_le_add ha ((first_bound hk hd ha hb hc).trans
      (div_le_self hY hk')))
  · rw [add_sub_cancel_left]
    exact second_bound hk hd ha hb hc he

/-- The assumed second-jet estimate from the trial criterion is eliminated.
Only the uncorrected jet bounds and the explicit square-root relations enter. -/
theorem raw_decay (hk : 1 ≤ k) (hd : k^2 ≤ D) (hg : 2*Z M ≤ k^2)
    {a b c d : ℝ} (ha : |a| ≤ M) (hb : |b| ≤ M) (hc : |c| ≤ M) (he : |d| ≤ M)
    (W W1 W2 : ℝ) (hw : W ≠ 0) (h0 : D+correction D a b = W^2)
    (h1 : a+jetFirst D a b c = 2*W*W1)
    (h2 : b+second D a b c d = 2*W1^2+2*W*W2) :
    |D-W^2-W2/(2*W)+3*W1^2/(4*W^2)| ≤ majorant (X M) M (Z M) (M+Y M) M/k^4 := by
  have hm : 0 ≤ M := (abs_nonneg _).trans ha
  obtain ⟨hg',hz,hy,hx⟩ := corrected_bounds hk hd hg ha hb hc he
  rw [corrected_residual W W1 W2 _ _ _ D a b hw h0 h1 h2 (by ring)]
  exact correction_decay _ _ _ _ _ _ k _ _ _ _ _ (zero_lt_one.trans_le hk) hg' hd
    (by unfold X; positivity) hx hb hz hy ha

end QBIR37Jets

namespace QBIR37Jets
open Filter Set QBIR35 QBIR37UV MeasureTheory
open scoped Topology

/-- A fourth-order estimate on a high-frequency tail suffices. The finite
band is controlled by continuity, without a smallness assumption on M. -/
theorem extend_tail (r : ℝ → ℝ) (hr : Continuous r) (T C : ℝ)
    (ht : ∀ k ≥ (1 : ℝ), T ≤ k^2 → |r k| ≤ C/k^4) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ k ≥ (1 : ℝ), |r k| ≤ A/k^4 := by
  let R : ℝ := max 1 T
  have hR : 1 ≤ R := le_max_left _ _
  have hcont : Continuous (fun k : ℝ => |r k| * k^4) :=
    hr.abs.mul (continuous_id.pow 4)
  obtain ⟨x, _, hx⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hR)
    hcont.continuousOn
  refine ⟨max (|r x| * x^4) C, le_trans (by positivity : 0 ≤ |r x| * x^4)
    (le_max_left _ _), ?_⟩
  intro k hk
  have hp : 0 < k := zero_lt_one.trans_le hk
  by_cases h : k ≤ R
  · have hb : |r k| * k^4 ≤ |r x| * x^4 := hx (show k ∈ Icc 1 R from ⟨hk,h⟩)
    exact (le_div_iff₀ (pow_pos hp 4)).mpr (hb.trans (le_max_left _ _))
  · have hT : T ≤ k := (le_max_right 1 T).trans (lt_of_not_ge h).le
    have hsq : k ≤ k^2 := by nlinarith
    exact (ht k hk (hT.trans hsq)).trans
      (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))

/-- The residual needs jet data only in the ultraviolet. The conclusion
concerns the weighted WKB residual, not the full stress-energy tensor. -/
theorem raw_radial_limit (r : ℝ → ℝ) (hr : Continuous r) (M : ℝ)
    (data : ∀ k ≥ (1 : ℝ), 2 * Z M ≤ k^2 →
      ∃ D a b c d W W1 W2 : ℝ, k^2 ≤ D ∧ |a| ≤ M ∧ |b| ≤ M ∧ |c| ≤ M ∧ |d| ≤ M ∧
        W ≠ 0 ∧ D + correction D a b = W^2 ∧
        a + jetFirst D a b c = 2*W*W1 ∧
        b + second D a b c d = 2*W1^2 + 2*W*W2 ∧
        r k = D-W^2-W2/(2*W)+3*W1^2/(4*W^2)) :
    Summable (QBIR34.shell r) ∧
    Tendsto (fun N : ℕ => ∫ k in (1 : ℝ)..((N : ℝ)+1), k^2*r k)
      atTop (𝓝 (∑' n, QBIR34.shell r n)) := by
  have tail : ∀ k ≥ (1 : ℝ), 2 * Z M ≤ k^2 →
      |r k| ≤ majorant (X M) M (Z M) (M+Y M) M / k^4 := by
    intro k hk hg
    obtain ⟨D,a,b,c,d,W,W1,W2,hd,ha,hb,hc,he,hw,h0,h1,h2,eq⟩ := data k hk hg
    rw [eq]
    exact raw_decay hk hd hg ha hb hc he W W1 W2 hw h0 h1 h2
  obtain ⟨A,hA,hdec⟩ := extend_tail r hr _ _ tail
  have hs := QBIR34.shell_summable r A hA hdec
  refine ⟨hs, ?_⟩
  simp_rw [QBIR34.cutoff_shells r hr]
  exact hs.hasSum.tendsto_sum_nat

end QBIR37Jets


/-!
R37. Local irreducibility in the massive, finite-mode system.

The proof uses two independent ingredients. A C¹ map cannot inject an open
n-dimensional set into fewer than n real coordinates. This is proved below
by successively taking regular level sets, including the locally constant
case. Independently, the scalar scale-factor germ distinguishes the modes.
The decoder will require no regularity. The construction uses positive
finite occupations, not a claim of existence of a renormalized vacuum.
-/

namespace QBIR37Dimension
open Set Filter Metric Module
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The zero-coordinate case of the dimension argument. -/
theorem open_singleton_rank (U : Set E) (ho : IsOpen U) (hu : U.Nonempty)
    (he : ∀ x ∈ U, ∀ y ∈ U, x = y) : finrank ℝ E ≤ 0 := by
  obtain ⟨x, hx⟩ := hu
  by_contra h
  have hn : Nontrivial E := (Module.finrank_pos_iff_of_free ℝ E).mp (lt_of_not_ge h)
  have hu' : U ∈ 𝓝[≠] x := mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hx)
  obtain ⟨y, hy, hyx⟩ := Filter.nonempty_of_mem (inter_mem hu' self_mem_nhdsWithin)
  exact (show y ≠ x from hyx) (he y hy x hx)

omit [FiniteDimensional ℝ E] in
/-- A right inverse to a nonzero real covector, normalized to one. -/
theorem unit_direction (A : E →L[ℝ] ℝ) (ha : A ≠ 0) : ∃ v, A v = 1 := by
  have h : ∃ w, A w ≠ 0 := by
    by_contra! hn
    exact ha (ContinuousLinearMap.ext hn)
  obtain ⟨w, hw⟩ := h
  exact ⟨(A w)⁻¹ • w, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hw]⟩

/-- Translate a graph in the transverse direction. -/
def graphMap (K : Submodule ℝ E) (x v : E) (u : K → ℝ) (y : K) : E :=
  x + ((y : E) + u y • v)

omit [FiniteDimensional ℝ E] in
theorem graph_injective (A : E →L[ℝ] ℝ) (x v : E) (hv : A v = 1)
    (u : LinearMap.ker A.toLinearMap → ℝ) :
    Function.Injective (graphMap (LinearMap.ker A.toLinearMap) x v u) := by
  intro y z he
  have hy : A (y : E) = 0 := y.property
  have hz : A (z : E) = 0 := z.property
  unfold graphMap at he
  have h := add_left_cancel he
  have hu := congrArg A h
  simp only [map_add, map_smul, hy, hz, hv, zero_add, smul_eq_mul, mul_one] at hu
  rw [hu] at h
  exact Subtype.ext (add_right_cancel h)

/-- A scalar regular level contains an injectively parametrized C¹ graph. -/
theorem regular_slice (f : E → ℝ) (x : E) (hf : ContDiffAt ℝ 1 f x)
    (ha : fderiv ℝ f x ≠ 0) :
    ∃ (K : Submodule ℝ E) (g : K → E), finrank ℝ E ≤ finrank ℝ K + 1 ∧
      Function.Injective g ∧ g 0 = x ∧ ContDiffAt ℝ 1 g 0 ∧
      ∀ᶠ y in 𝓝 (0 : K), f (g y) = f x := by
  let A := fderiv ℝ f x
  let K := LinearMap.ker A.toLinearMap
  let : CompleteSpace K := FiniteDimensional.completeSpace ℝ K
  obtain ⟨v, hv⟩ := unit_direction A ha
  let T : (K × ℝ) →L[ℝ] E :=
    K.subtypeL.comp (ContinuousLinearMap.fst ℝ K ℝ) +
      (ContinuousLinearMap.snd ℝ K ℝ).smulRight v
  let d : K × ℝ → E := fun p => x + T p
  have h0 : d 0 = x := by simp [d]
  have hd : HasFDerivAt d T 0 := T.hasFDerivAt.const_add x
  have hfx : ContDiffAt ℝ 1 f (d 0) := by rw [h0]; exact hf
  have hF : ContDiffAt ℝ 1 (f ∘ d) 0 :=
    hfx.comp 0 (contDiffAt_const.add T.contDiff.contDiffAt)
  have hdF : fderiv ℝ (f ∘ d) 0 = A.comp T := by
    rw [(hfx.differentiableAt_one.hasFDerivAt.comp 0 hd).fderiv, h0]
  have hi : (fderiv ℝ (f ∘ d) 0 ∘L ContinuousLinearMap.inr ℝ K ℝ).IsInvertible := by
    rw [hdF]
    refine ⟨ContinuousLinearEquiv.refl ℝ ℝ, ?_⟩
    apply ContinuousLinearMap.ext
    intro t
    change t = A (((0 : K) : E) + t • v)
    simp [hv]
  let u := hF.implicitFunction one_ne_zero hi
  have hu : ContDiffAt ℝ 1 u (0 : K) := hF.contDiffAt_implicitFunction one_ne_zero hi
  have hu0 : u 0 = 0 := hF.implicitFunction_apply_self one_ne_zero hi
  refine ⟨K, graphMap K x v u, ?_, graph_injective A x v hv u, ?_, ?_, ?_⟩
  · have hr := A.toLinearMap.finrank_range_add_finrank_ker
    have hb := (LinearMap.range A.toLinearMap).finrank_le
    rw [Module.finrank_self] at hb
    change finrank ℝ E ≤ finrank ℝ (LinearMap.ker A.toLinearMap) + 1
    omega
  · simp [graphMap, hu0]
  · have hg : ContDiffAt ℝ 1 (fun y : K => (y, u y)) (0 : K) :=
      contDiffAt_id.prodMk hu
    have hdg : ContDiffAt ℝ 1 d ((0 : K), u 0) :=
      contDiffAt_const.add T.contDiff.contDiffAt
    have hcomp : ContDiffAt ℝ 1 (d ∘ (fun y : K => (y, u y))) (0 : K) :=
      hdg.comp (0 : K) hg
    exact hcomp
  · have he : ∀ᶠ y in 𝓝 (0 : K), f (d (y, u y)) = f (d 0) :=
      hF.eventually_apply_implicitFunction one_ne_zero hi
    rw [h0] at he
    exact he

/-- One scalar output can reduce the local dimension by at most one.
The exceptional case of a vanishing differential needs no regularity
assumption on the level set. -/
theorem scalar_slice (U : Set E) (ho : IsOpen U) (hu : U.Nonempty)
    (f : E → ℝ) (hf : ∀ x ∈ U, ContDiffAt ℝ 1 f x) :
    ∃ (K : Submodule ℝ E) (g : K → E) (S : Set K) (c : ℝ),
      finrank ℝ E ≤ finrank ℝ K + 1 ∧ IsOpen S ∧ S.Nonempty ∧
      Function.Injective g ∧ ∀ y ∈ S, g y ∈ U ∧ ContDiffAt ℝ 1 g y ∧ f (g y) = c := by
  by_cases h : ∃ x ∈ U, fderiv ℝ f x ≠ 0
  · obtain ⟨x, hx, hn⟩ := h
    obtain ⟨K, g, hr, hi, hg, hd, he⟩ := regular_slice f x (hf x hx) hn
    have hm : ∀ᶠ y in 𝓝 (0 : K), g y ∈ U :=
      hd.continuousAt.eventually (ho.eventually_mem (by rw [hg]; exact hx))
    have hs : ∀ᶠ y in 𝓝 (0 : K), g y ∈ U ∧ ContDiffAt ℝ 1 g y ∧ f (g y) = f x :=
      hm.and ((hd.eventually (by simp)).and he)
    obtain ⟨S, hS, hso, hz⟩ := _root_.mem_nhds_iff.mp hs
    exact ⟨K, g, S, f x, hr, hso, ⟨0, hz⟩, hi, fun _ hy => hS hy⟩
  · push Not at h
    obtain ⟨x, hx⟩ := hu
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp ho x hx
    let K : Submodule ℝ E := ⊤
    refine ⟨K, K.subtypeL, K.subtypeL ⁻¹' ball x r, f x, ?_,
      isOpen_ball.preimage K.subtypeL.continuous,
      ⟨⟨x, by simp [K]⟩, mem_ball_self hr⟩, fun _ _ he => Subtype.ext he, ?_⟩
    · simp [K]
    · intro y hy
      have hy' : (y : E) ∈ ball x r := hy
      refine ⟨hb hy', K.subtypeL.contDiff.contDiffAt, ?_⟩
      exact isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball x r).isPreconnected
        (fun z hz => (hf z (hb hz)).differentiableAt_one.differentiableWithinAt)
        (fun {z} hz => h z (hb hz)) hy' (mem_ball_self hr)

/-- Dimension obstruction for an arbitrary nonlinear C¹ encoder. -/
theorem c1_dimension (n : ℕ) :
    ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
      (U : Set X), IsOpen U → U.Nonempty → ∀ e : X → Fin n → ℝ,
        (∀ x ∈ U, ContDiffAt ℝ 1 e x) → Set.InjOn e U → finrank ℝ X ≤ n := by
  induction n with
  | zero =>
    intro X _ _ _ U ho hu e _ hi
    apply open_singleton_rank U ho hu
    exact fun _ hx _ hy => hi hx hy (funext fun i => Fin.elim0 i)
  | succ n ih =>
    intro X _ _ _ U ho hu e hd hi
    obtain ⟨K, g, S, c, hr, hs, hn, hg, h⟩ := scalar_slice U ho hu
      (fun x => e x 0) (fun x hx => contDiffAt_pi.mp (hd x hx) 0)
    have hb : finrank ℝ K ≤ n := by
      apply ih S hs hn (fun y i => e (g y) i.succ)
      · intro y hy
        exact contDiffAt_pi.mpr fun i =>
          (contDiffAt_pi.mp (hd _ (h y hy).1) i.succ).comp y (h y hy).2.1
      · intro y hy z hz he
        apply hg
        apply hi (h y hy).1 (h z hz).1
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact (h y hy).2.2.trans (h z hz).2.2.symm
        · exact congrFun he j
    omega

end QBIR37Dimension

namespace QBIR37Modes
open Filter Set Metric
open scoped Topology BigOperators

/-- Only behavior in some neighborhood of the common initial time matters. -/
theorem local_constant (f : ℝ → ℝ) (h : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt f 0 t) :
    ∀ᶠ t in 𝓝 (0 : ℝ), f t = f 0 := by
  obtain ⟨r, hr, hs⟩ := Metric.eventually_nhds_iff_ball.mp h
  have hc := QBIR29.interval_constant (ball (0 : ℝ) r) (convex_ball _ _) (mem_ball_self hr)
    (fun t => f t - f 0) (fun t ht => (hs t ht).sub_const _) (sub_self _)
  exact Filter.eventually_of_mem (ball_mem_nhds (0 : ℝ) hr) fun t ht => sub_eq_zero.mp (hc t ht)

theorem derivative_germ (f g u v : ℝ → ℝ) (he : f =ᶠ[𝓝 0] g)
    (hf : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt f (u t) t)
    (hg : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt g (v t) t) : u =ᶠ[𝓝 0] v := by
  filter_upwards [he.deriv, hf, hg] with t ht h₁ h₂
  exact h₁.deriv.symm.trans (ht.trans h₂.deriv)

/-- Equality of normalized modes is derived locally. No global bound on
the frequency and no global uniqueness assumption are needed. -/
theorem normalized_unique (q p r b K : ℝ → ℝ)
    (hq : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt q (p t) t ∧ HasDerivAt p (-K t*q t) t)
    (hr : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt r (b t) t ∧ HasDerivAt b (-K t*r t) t)
    (q0 : q 0 = 1) (r0 : r 0 = 1) (p0 : p 0 = 0) (b0 : b 0 = 0) :
    q =ᶠ[𝓝 0] r := by
  have hw : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (p*r-q*b) 0 t := by
    filter_upwards [hq, hr] with t h₁ h₂
    exact ((h₁.2.mul h₂.1).sub (h₁.1.mul h₂.2)).congr_deriv (by ring)
  have hn : ∀ᶠ t in 𝓝 (0 : ℝ), r t ≠ 0 :=
    hr.self_of_nhds.1.continuousAt.eventually_ne (by rw [r0]; exact one_ne_zero)
  have hd : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (q/r) 0 t := by
    filter_upwards [hq, hr, hn, local_constant _ hw] with t h₁ h₂ ht he
    have hz : p t*r t-q t*b t = 0 := by
      simpa only [Pi.sub_apply, Pi.mul_apply, p0, b0, zero_mul, mul_zero, sub_zero] using he
    exact (h₁.1.div h₂.1 ht).congr_deriv (by rw [hz, zero_div])
  filter_upwards [local_constant _ hd, hn] with t he ht
  apply (div_eq_one_iff_eq ht).mp
  simpa only [Pi.div_apply, q0, r0, div_one, one_mul] using he

variable {I : Type*}

/-- Normalized real modes used for the positive finite covariance increment. -/
structure Modes (k : I → ℝ) (V : ℝ → ℝ) (q p : I → ℝ → ℝ) : Prop where
  q0 : ∀ i, q i 0 = 1
  p0 : ∀ i, p i 0 = 0
  eqs : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, HasDerivAt (q i) (p i t) t ∧
    HasDerivAt (p i) (-(k i+V t)*q i t) t

variable {k : I → ℝ} {V Z : ℝ → ℝ} {q p r b : I → ℝ → ℝ}

theorem Modes.change_potential (h : Modes k V q p) (e : V =ᶠ[𝓝 0] Z) :
    Modes k Z q p := by
  refine ⟨h.q0, h.p0, ?_⟩
  filter_upwards [e, h.eqs] with t ht hq
  rw [← ht]
  exact hq

theorem Modes.common [Fintype I] (h : Modes k V q p) (h' : Modes k Z r b)
    (e : V =ᶠ[𝓝 0] Z) : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, q i t = r i t := by
  apply Filter.eventually_all.mpr
  intro i
  exact normalized_unique (q i) (p i) (r i) (b i) (fun t => k i + Z t)
    ((h.change_potential e).eqs.mono fun _ ht => ht i)
    (h'.eqs.mono fun _ ht => ht i) (h.q0 i) (h'.q0 i) (h.p0 i) (h'.p0 i)

/-- The four entries needed by the finite-regularity moment argument.
No infinite smoothness of the potential is imposed. -/
def jets (k : I → ℝ) (V D : ℝ → ℝ) (q p : I → ℝ → ℝ) (i : I) : ℕ → ℝ → ℝ
  | 0 => fun t => q i t ^ 2
  | 1 => fun t => 2*q i t*p i t
  | 2 => fun t => 2*(p i t ^ 2-(k i+V t)*q i t ^ 2)
  | _ + 3 => fun t => -4*(k i+V t)*(2*q i t*p i t)-2*D t*q i t ^ 2

theorem Modes.jet_laws (h : Modes k V q p) (D : ℝ → ℝ)
    (hd : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt V (D t) t) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i j, j < 3 →
      HasDerivAt (jets k V D q p i j) (jets k V D q p i (j+1) t) t := by
  filter_upwards [h.eqs, hd] with t ht hv
  intro i j hj
  interval_cases j
  · exact QBIR11.oscillator_square_first _ _ _ (ht i).1
  · exact QBIR11.oscillator_square_second _ _ _ _ (ht i).1 (ht i).2
  · exact QBIR13.variable_square_third (q i) (p i) (fun u => k i+V u) t (D t)
      (ht i).1 (ht i).2 (hv.const_add (k i))

theorem Modes.jet_initial (h : Modes k V q p) (D : ℝ → ℝ) (i : I) :
    jets k V D q p i 0 0 = 1 ∧ jets k V D q p i 2 0 = -2*k i-2*V 0 := by
  constructor
  · change q i 0 ^ 2 = 1
    rw [h.q0, one_pow]
  · change 2*(p i 0 ^ 2-(k i+V 0)*q i 0 ^ 2) = _
    rw [h.q0, h.p0]
    ring

variable [Fintype I]

def source (w : I → ℝ) (q : I → ℝ → ℝ) (t : ℝ) : ℝ := ∑ i, w i * q i t ^ 2

theorem source_sub (w z : I → ℝ) (q : I → ℝ → ℝ) :
    source (w-z) q = source w q - source z q := by
  funext t
  simp only [source, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem Modes.null_source (h : Modes k V q p) (hk : Function.Injective k)
    (D : ℝ → ℝ) (hd : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt V (D t) t)
    (w : I → ℝ) (hw : ∀ᶠ t in 𝓝 (0 : ℝ), source w q t = 0) : w = 0 := by
  classical
  obtain ⟨δ, hδ, hs⟩ := Metric.eventually_nhds_iff_ball.mp ((h.jet_laws D hd).and hw)
  apply QBIR29.interval_separation k w hk (jets k V D q p) V D (ball 0 δ)
    isOpen_ball (convex_ball _ _) (mem_ball_self hδ)
  · exact fun i j t hj ht => (hs t ht).1 i j hj
  · exact fun _ _ _ => rfl
  · exact fun i => (h.jet_initial D i).1
  · exact fun i => (h.jet_initial D i).2
  · intro t ht
    simpa only [QBIR27.moment, pow_zero, mul_one, jets, source] using (hs t ht).2

theorem Modes.identify (h : Modes k V q p) (h' : Modes k Z r b)
    (hk : Function.Injective k) (e : V =ᶠ[𝓝 0] Z)
    (D : ℝ → ℝ) (hd : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt V (D t) t)
    (w z : I → ℝ) (he : source w q =ᶠ[𝓝 0] source z r) : w = z := by
  apply sub_eq_zero.mp
  apply h.null_source hk D hd (w-z)
  filter_upwards [he, h.common h' e] with t ht hu
  rw [source_sub, Pi.sub_apply, ht]
  apply sub_eq_zero.mpr
  unfold source
  exact Finset.sum_congr rfl fun i _ => by rw [hu i]

/-- A common background functional may contain local counterterms,
nonlocal terms respecting germ equality, or a common renormalized limit. -/
def LocalBackground (F : (ℝ → ℝ) → ℝ → ℝ) : Prop :=
  ∀ a b : ℝ → ℝ, a =ᶠ[𝓝 0] b → F a =ᶠ[𝓝 0] F b

structure Evolution (k w : I → ℝ) (m c : ℝ) (F : (ℝ → ℝ) → ℝ → ℝ)
    (a v : ℝ → ℝ) (q p : I → ℝ → ℝ) : Prop where
  init : a 0 ≠ 0
  modes : Modes k (fun t => m^2*a t^2) q p
  flow : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt a (v t) t ∧
    HasDerivAt v (F a t+c*a t*source w q t) t

variable {w z : I → ℝ} {m c : ℝ} {F : (ℝ → ℝ) → ℝ → ℝ} {a v a' v' : ℝ → ℝ}

theorem Evolution.potential_deriv (h : Evolution k w m c F a v q p) :
    ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun u => m^2*a u^2) (2*m^2*a t*v t) t := by
  filter_upwards [h.flow] with t ht
  exact ((ht.1.pow 2).const_mul (m^2)).congr_deriv (by norm_num; ring)

theorem Evolution.same_source (h : Evolution k w m c F a v q p)
    (h' : Evolution k z m c F a' v' r b) (hl : LocalBackground F)
    (hc : c ≠ 0) (e : a =ᶠ[𝓝 0] a') : source w q =ᶠ[𝓝 0] source z r := by
  have ev := derivative_germ a a' v v' e (h.flow.mono fun _ ht => ht.1)
    (h'.flow.mono fun _ ht => ht.1)
  have ea := derivative_germ v v' (fun t => F a t+c*a t*source w q t)
    (fun t => F a' t+c*a' t*source z r t) ev
    (h.flow.mono fun _ ht => ht.2) (h'.flow.mono fun _ ht => ht.2)
  have hn := h.flow.self_of_nhds.1.continuousAt.eventually_ne h.init
  filter_upwards [e, hl a a' e, ea, hn] with t ht hf he ha
  change F a t+c*a t*source w q t = F a' t+c*a' t*source z r t at he
  rw [← ht, ← hf] at he
  exact mul_left_cancel₀ (mul_ne_zero hc ha) (add_left_cancel he)

/-- No hypothesis of injective response, distinct solutions, or a supplied
jet hierarchy. Equal scale-factor germs force equality of all weights. -/
theorem Evolution.rigidity (h : Evolution k w m c F a v q p)
    (h' : Evolution k z m c F a' v' r b) (hk : Function.Injective k)
    (hl : LocalBackground F) (hc : c ≠ 0) (e : a =ᶠ[𝓝 0] a') : w = z := by
  refine h.modes.identify h'.modes hk ?_ _ h.potential_deriv w z (h.same_source h' hl hc e)
  filter_upwards [e] with t ht
  simp only [ht]

end QBIR37Modes

namespace QBIR37Flow
open Set Filter Metric QBIR37Modes
open scoped Topology BigOperators

variable {I : Type*} [Fintype I]

/-- Weights are included as frozen coordinates to obtain one time
interval simultaneously for an open set of initial occupations. -/
abbrev Phase (I : Type*) := (ℝ × ℝ) × (I → ℝ × ℝ) × (I → ℝ)

def initial (u : ℝ) (w : I → ℝ) : Phase I := ((1,u), (fun _ => (1,0)), w)

def drift (K L : ℝ) (a : ℝ → ℝ) (t : ℝ) := -K*a t+2*L*a t^3/3

def rhs (k : I → ℝ) (m K L : ℝ) (x : Phase I) : Phase I :=
  ((x.1.2, -K*x.1.1 + 2*L*x.1.1^3/3 +
    m^2*x.1.1*(∑ i, x.2.2 i * (x.2.1 i).1^2)),
    (fun i => ((x.2.1 i).2, -(k i^2+m^2*x.1.1^2)*(x.2.1 i).1)), 0)

theorem rhs_smooth (k : I → ℝ) (m K L : ℝ) :
    ContDiff ℝ 1 (rhs k m K L) := by
  unfold rhs
  fun_prop

omit [Fintype I] in
theorem initial_continuous (u : ℝ) : Continuous (initial (I := I) u) := by
  unfold initial
  fun_prop

theorem drift_local (K L : ℝ) : LocalBackground (drift K L) := by
  intro a b e
  filter_upwards [e] with t ht
  unfold drift
  rw [ht]

/-- Component projections for ordinary time derivatives. -/
theorem pair_deriv {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : ℝ → X × Y} {v : X × Y} {t : ℝ}
    (h : HasDerivAt f v t) :
    HasDerivAt (fun u => (f u).1) v.1 t ∧ HasDerivAt (fun u => (f u).2) v.2 t := by
  have h₁ := h.hasFDerivAt.fst.hasDerivAt
  have h₂ := h.hasFDerivAt.snd.hasDerivAt
  change HasDerivAt _ ((1 : ℝ) • v).1 t at h₁
  change HasDerivAt _ ((1 : ℝ) • v).2 t at h₂
  rw [one_smul] at h₁ h₂
  exact ⟨h₁,h₂⟩

structure Orbit (k w : I → ℝ) (m K L u : ℝ) (x : ℝ → Phase I) : Prop where
  init : x 0 = initial u w
  ode : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt x (rhs k m K L (x t)) t

variable {k w : I → ℝ} {m K L u : ℝ} {x y : ℝ → Phase I}

def scale (x : ℝ → Phase I) (t : ℝ) := (x t).1.1
def speed (x : ℝ → Phase I) (t : ℝ) := (x t).1.2
def pos (x : ℝ → Phase I) (i : I) (t : ℝ) := ((x t).2.1 i).1
def mom (x : ℝ → Phase I) (i : I) (t : ℝ) := ((x t).2.1 i).2
def spectrum (k : I → ℝ) (i : I) := k i ^ 2

/-- Local well-posedness of the full polynomial system, with no
Picard bound supplied by the caller. -/
theorem exists_orbit (k w : I → ℝ) (m K L u : ℝ) :
    ∃ x, Orbit k w m K L u x := by
  obtain ⟨x, hx, ε, hε, hd⟩ :=
    ((rhs_smooth k m K L).contDiffAt (x := initial u w)).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  exact ⟨x, hx, Filter.eventually_of_mem (Ioo_mem_nhds (by linarith : (0:ℝ)-ε < 0)
    (by linarith : (0:ℝ) < 0+ε)) hd⟩

theorem Orbit.unique (h : Orbit k w m K L u x) (h' : Orbit k w m K L u y) :
    x =ᶠ[𝓝 0] y := by
  have hd : ContDiffAt ℝ 1 (rhs k m K L) (initial u w) := (rhs_smooth k m K L).contDiffAt
  obtain ⟨C, S, hs, hl⟩ := hd.exists_lipschitzOnWith
  have hx : ∀ᶠ t in 𝓝 (0 : ℝ), x t ∈ S := by
    have hn : S ∈ 𝓝 (x 0) := by rw [h.init]; exact hs
    exact h.ode.self_of_nhds.continuousAt.tendsto hn
  have hy : ∀ᶠ t in 𝓝 (0 : ℝ), y t ∈ S := by
    have hn : S ∈ 𝓝 (y 0) := by rw [h'.init]; exact hs
    exact h'.ode.self_of_nhds.continuousAt.tendsto hn
  exact ODE_solution_unique_of_eventually (v := fun _ => rhs k m K L)
    (s := fun _ => S) (K := C) (Eventually.of_forall fun _ => hl)
    (h.ode.and hx) (h'.ode.and hy) (h.init.trans h'.init.symm)

theorem Orbit.weights (h : Orbit k w m K L u x) :
    ∀ᶠ t in 𝓝 (0 : ℝ), (x t).2.2 = w := by
  have hh : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, (x t).2.2 i = w i := by
    apply Filter.eventually_all.mpr
    intro i
    have hd : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun s => (x s).2.2 i) 0 t := by
      filter_upwards [h.ode] with t ht
      exact hasDerivAt_pi.mp (pair_deriv (pair_deriv ht).2).2 i
    have he := local_constant _ hd
    simpa only [h.init, initial] using he
  exact hh.mono fun _ he => funext he

theorem Orbit.modes (h : Orbit k w m K L u x) :
    Modes (spectrum k) (fun t => m^2*scale x t^2) (pos x) (mom x) := by
  refine ⟨fun i => ?_, fun i => ?_, ?_⟩
  · simp only [pos, h.init, initial]
  · simp only [mom, h.init, initial]
  · filter_upwards [h.ode] with t ht
    intro i
    exact pair_deriv (hasDerivAt_pi.mp (pair_deriv (pair_deriv ht).2).1 i)

theorem Orbit.evolution (h : Orbit k w m K L u x) :
    Evolution (spectrum k) w m (m^2) (drift K L) (scale x) (speed x) (pos x) (mom x) := by
  refine ⟨by simp [scale, h.init, initial], h.modes, ?_⟩
  filter_upwards [h.ode, h.weights] with t ht hw
  have hv := pair_deriv (pair_deriv ht).1
  rw [← hw]
  exact hv

theorem Orbit.scale_positive (h : Orbit k w m K L u x) :
    ∀ᶠ t in 𝓝 (0 : ℝ), 0 < scale x t :=
  h.evolution.flow.self_of_nhds.1.continuousAt.tendsto
    (Ioi_mem_nhds (by simp [scale, h.init, initial] : 0 < scale x 0))

theorem Orbit.identify {z : I → ℝ} (h : Orbit k w m K L u x) (h' : Orbit k z m K L u y)
    (hk : Function.Injective (spectrum k)) (hm : m ≠ 0) (he : scale x =ᶠ[𝓝 0] scale y) :
    w = z :=
  h.evolution.rigidity h'.evolution hk (drift_local K L) (pow_ne_zero 2 hm) he

/-- The rescaled energy, including the compensating mode. -/
def total (k w : I → ℝ) (m : ℝ) (x : ℝ → Phase I) (t : ℝ) : ℝ :=
  ∑ i, w i * QBIR24.energy (k i) m (scale x t) (pos x i t) (mom x i t)

def cost (k : I → ℝ) (m : ℝ) (i : I) := k i^2+m^2

theorem Orbit.initial_energy (h : Orbit k w m K L u x) :
    total k w m x 0 = ∑ i, cost k m i * w i := by
  unfold total
  apply Finset.sum_congr rfl
  intro i _
  simp only [QBIR24.energy, scale, pos, mom, h.init, initial, cost]
  ring

theorem Orbit.energy_derivative (h : Orbit k w m K L u x) :
    ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (total k w m x)
      (2*m^2*scale x t*speed x t*source w (pos x) t) t := by
  filter_upwards [h.evolution.flow, h.modes.eqs] with t ha hq
  unfold source
  rw [Finset.mul_sum]
  unfold total
  apply HasDerivAt.fun_sum
  intro i _
  have hi := QBIR24.energy_hasDeriv (k i) m (scale x) (pos x i) (mom x i) t (speed x t)
    ha.1 (hq i).1 (hq i).2
  exact (hi.const_mul (w i)).congr_deriv (by ring)

def balance (k w : I → ℝ) (m K L : ℝ) (x : ℝ → Phase I) (t : ℝ) :=
  speed x t^2+K*scale x t^2-L*scale x t^4/3-total k w m x t

theorem Orbit.balance_derivative (h : Orbit k w m K L u x) :
    ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (balance k w m K L x) 0 t := by
  filter_upwards [h.evolution.flow, h.energy_derivative] with t ha he
  have hd := (((ha.2.pow 2).add ((ha.1.pow 2).const_mul K)).sub
    (((ha.1.pow 4).const_mul L).div_const 3)).sub he
  have hh : HasDerivAt (balance k w m K L x) _ t := hd
  apply hh.congr_deriv
  norm_num [drift]
  ring

theorem Orbit.conservation (h : Orbit k w m K L u x)
    (h0 : u^2+K-L/3 = ∑ i, cost k m i * w i) :
    ∀ᶠ t in 𝓝 (0 : ℝ), balance k w m K L x t = 0 := by
  have hz : balance k w m K L x 0 = 0 := by
    unfold balance
    rw [h.initial_energy, ← h0]
    simp [scale, speed, h.init, initial]
  exact (local_constant _ h.balance_derivative).mono fun _ ht => ht.trans hz

theorem Orbit.friedmann (h : Orbit k w m K L u x)
    (h0 : u^2+K-L/3 = ∑ i, cost k m i * w i) :
    ∀ᶠ t in 𝓝 (0 : ℝ),
    QBIR22.constraint (scale x t) (speed x t) K L 6
      (QBIR24.density (scale x t) (total k w m x t)) = 0 := by
  filter_upwards [h.conservation h0, h.scale_positive] with t he ha
  refine Eq.trans ?_ he
  unfold QBIR22.constraint QBIR24.density balance
  have hz : 2 * scale x t ^ 4 ≠ 0 := by positivity
  have hcan := mul_div_cancel₀ (total k w m x t) hz
  linear_combination -hcan

end QBIR37Flow

namespace QBIR37Chart
open QBIR37Flow QBIR37Modes Set Filter Metric
open scoped Topology BigOperators

abbrev Vec (n : ℕ) := Fin n → ℝ
variable {n : ℕ}

/-- Mode zero participates in the same dynamical equations as the other modes. -/
def freq (n : ℕ) (i : Fin (n+1)) : ℝ := i.val

theorem distinct (n : ℕ) : Function.Injective (spectrum (freq n)) := by
  intro i j he
  change (i.val : ℝ)^2 = (j.val : ℝ)^2 at he
  have h : (i.val : ℝ) = (j.val : ℝ) := by
    rcases (sq_eq_sq_iff_eq_or_eq_neg).mp he with h | h
    · exact h
    · linarith [Nat.cast_nonneg (α := ℝ) i.val, Nat.cast_nonneg (α := ℝ) j.val]
  exact Fin.ext (Nat.cast_injective h)

def price (n : ℕ) (m : ℝ) (i : Fin n) := cost (freq n) m i.succ
def capacity (K L u : ℝ) := u^2+K-L/3
def patch (n : ℕ) (m K L u : ℝ) :=
  QBIR25.budget (price n m) (m^2) (capacity K L u / m^2)

def weights (m K L u : ℝ) (w : Vec n) : Vec (n+1) :=
  Fin.cons (QBIR23.compensated (price n m) (m^2) (capacity K L u / m^2) w) w

theorem weights_tail (m K L u : ℝ) (w : Vec n) (i : Fin n) :
    weights m K L u w i.succ = w i := by simp [weights]

theorem weights_injective (m K L u : ℝ) :
    Function.Injective (weights (n := n) m K L u) := by
  intro w z h
  funext i
  exact (weights_tail m K L u w i).symm.trans ((congrFun h i.succ).trans
    (weights_tail m K L u z i))

theorem weights_continuous (m K L u : ℝ) :
    Continuous (weights (n := n) m K L u) := by
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [weights, Fin.cons_zero, QBIR23.compensated]
    fun_prop
  · simp only [weights_tail]
    exact continuous_apply j

theorem patch_open (n : ℕ) (m K L u : ℝ) : IsOpen (patch n m K L u) :=
  QBIR25.budget_open _ _ _

variable {m K L u : ℝ} {w z : Vec n}

theorem patch_nonempty (n : ℕ) (hm : m ≠ 0) (hc : 0 < capacity K L u) :
    (patch n m K L u).Nonempty :=
  QBIR25.budget_nonempty _ _ _ (sq_pos_of_ne_zero hm) (div_pos hc (sq_pos_of_ne_zero hm))

theorem weights_positive (hm : m ≠ 0) (hw : w ∈ patch n m K L u) :
    ∀ i, 0 < weights m K L u w i := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [weights, Fin.cons_zero]
    exact (QBIR25.budget_compensator (price n m) (m^2) (capacity K L u/m^2)
      (sq_pos_of_ne_zero hm) w hw).1
  · rw [weights_tail]
    exact hw.1 j

theorem weights_energy (hm : m ≠ 0) (w : Vec n) :
    u^2+K-L/3 = ∑ i, cost (freq n) m i * weights m K L u w i := by
  rw [Fin.sum_univ_succ]
  have h0 : cost (freq n) m 0 = m^2 := by simp [cost, freq]
  rw [h0]
  have hc := QBIR23.compensated_constraint (price n m) (m^2) (capacity K L u/m^2)
    (pow_ne_zero 2 hm) w
  rw [mul_div_cancel₀ _ (pow_ne_zero 2 hm)] at hc
  simpa only [weights, Fin.cons_zero, Fin.cons_succ, price, capacity] using hc.symm

/-- A physical history in the normalized coupling convention g = 6. -/
def Realizes (m K L u : ℝ) (w : Vec n) (a : ℝ → ℝ) : Prop :=
  ∃ x, Orbit (freq n) (weights m K L u w) m K L u x ∧ scale x =ᶠ[𝓝 0] a

theorem realization (m K L u : ℝ) (w : Vec n) : ∃ a, Realizes m K L u w a := by
  obtain ⟨x,hx⟩ := exists_orbit (freq n) (weights m K L u w) m K L u
  exact ⟨scale x, x, hx, EventuallyEq.rfl⟩

theorem realizes_unique {a b : ℝ → ℝ} (ha : Realizes m K L u w a)
    (hb : Realizes m K L u w b) : a =ᶠ[𝓝 0] b := by
  obtain ⟨x,hx,ex⟩ := ha
  obtain ⟨y,hy,ey⟩ := hb
  apply ex.symm.trans
  refine EventuallyEq.trans ?_ ey
  filter_upwards [hx.unique hy] with t ht
  unfold scale
  rw [ht]

theorem realizes_separate {a b : ℝ → ℝ} (hm : m ≠ 0) (ha : Realizes m K L u w a)
    (hb : Realizes m K L u z b) (he : a =ᶠ[𝓝 0] b) : w = z := by
  obtain ⟨x,hx,ex⟩ := ha
  obtain ⟨y,hy,ey⟩ := hb
  exact weights_injective m K L u (hx.identify hy (distinct n) hm (ex.trans (he.trans ey.symm)))

theorem realizes_iff {a b : ℝ → ℝ} (hm : m ≠ 0) (ha : Realizes m K L u w a)
    (hb : Realizes m K L u z b) : a =ᶠ[𝓝 0] b ↔ w = z := by
  refine ⟨realizes_separate hm ha hb, ?_⟩
  rintro rfl
  exact realizes_unique ha hb

theorem arbitrarily_close {a b : ℝ → ℝ} (hm : m ≠ 0) (ha : Realizes m K L u w a)
    (hb : Realizes m K L u z b) (hne : w ≠ z) (ε : ℝ) (hε : 0 < ε) :
    ∃ t : ℝ, |t| < ε ∧ a t ≠ b t := by
  by_contra! hh
  apply hne
  apply realizes_separate hm ha hb
  exact Metric.eventually_nhds_iff_ball.mpr ⟨ε, hε, fun t ht =>
    hh t (by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using ht)⟩

/-- Uniform local existence for a whole open chart around any interior point. -/
theorem common_time (hw : w ∈ patch n m K L u) :
    ∃ U : Set (Vec n), IsOpen U ∧ w ∈ U ∧ U ⊆ patch n m K L u ∧
      ∃ ε > (0 : ℝ), ∀ z ∈ U, ∃ x : ℝ → Phase (Fin (n+1)),
        x 0 = initial u (weights m K L u z) ∧
        ∀ t ∈ Ioo (-ε) ε, HasDerivAt x (rhs (freq n) m K L (x t)) t := by
  let J := fun z : Vec n => initial u (weights m K L u z)
  have hj : Continuous J := (initial_continuous u).comp (weights_continuous m K L u)
  have hf : ContDiffAt ℝ 1 (rhs (freq n) m K L) (J w) := (rhs_smooth _ _ _ _).contDiffAt
  obtain ⟨r, hr, ε, hε, hf'⟩ := hf.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt 0
  refine ⟨patch n m K L u ∩ J ⁻¹' ball (J w) r,
    (patch_open _ _ _ _ _).inter (isOpen_ball.preimage hj),
    ⟨hw, (show J w ∈ ball (J w) r from mem_ball_self hr)⟩, inter_subset_left, ε, hε, ?_⟩
  intro z hz
  obtain ⟨x,hx,hd⟩ := hf' (J z) (ball_subset_closedBall hz.2)
  exact ⟨x, hx, by simpa only [zero_sub, zero_add] using hd⟩

/-- Admissibility, identical initial data, and exact constraint propagation
for each of the histories used in the obstruction. -/
theorem physical_family (hm : m ≠ 0) (hw : w ∈ patch n m K L u) :
    (∀ i, 0 < weights m K L u w i) ∧
    ∃ x, Orbit (freq n) (weights m K L u w) m K L u x ∧
      scale x 0 = 1 ∧ speed x 0 = u ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), 0 < scale x t ∧
        QBIR22.constraint (scale x t) (speed x t) K L 6
          (QBIR24.density (scale x t) (total (freq n) (weights m K L u w) m x t)) = 0 := by
  obtain ⟨x,hx⟩ := exists_orbit (freq n) (weights m K L u w) m K L u
  exact ⟨weights_positive hm hw, x, hx, by simp [scale, hx.init, initial],
    by simp [speed, hx.init, initial], hx.scale_positive.and (hx.friedmann (weights_energy hm w))⟩

end QBIR37Chart

namespace QBIR37
open QBIR37Chart QBIR37Flow QBIR37Modes Set Filter
open scoped Topology BigOperators

variable {n d : ℕ} {m K L u : ℝ}
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- Coordinate-free form of the C¹ obstruction. -/
theorem dimension_bound {U : Set (Vec n)} (ho : IsOpen U) (hn : U.Nonempty)
    (E : Vec n → P) (he : ContDiffOn ℝ 1 E U) (hi : InjOn E U) :
    n ≤ Module.finrank ℝ P := by
  let J : P ≃L[ℝ] Vec (Module.finrank ℝ P) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Vec])
  have h := QBIR37Dimension.c1_dimension (Module.finrank ℝ P) U ho hn (J ∘ E)
    (fun x hx => J.toContinuousLinearMap.contDiff.contDiffAt.comp x
      ((he x hx).contDiffAt (ho.mem_nhds hx)))
    (fun _ hx _ hy e => hi hx hy (J.injective e))
  simpa [Vec] using h

theorem collision {U : Set (Vec n)} (ho : IsOpen U) (hn : U.Nonempty)
    (E : Vec n → P) (he : ContDiffOn ℝ 1 E U) (hd : Module.finrank ℝ P < n) :
    ∃ w ∈ U, ∃ z ∈ U, w ≠ z ∧ E w = E z := by
  by_contra h
  refine (not_le.mpr hd) (dimension_bound ho hn E he ?_)
  intro w hw z hz e
  exact Classical.byContradiction fun hne => h ⟨w, hw, z, hz, hne, e⟩

/-- The coding obstruction only needs a solution for each decoded germ.
This version allows an arbitrary common background functional. -/
theorem background_dimension {U : Set (Vec n)} (ho : IsOpen U) (hn : U.Nonempty)
    (k : Fin (n+1) → ℝ) (hk : Function.Injective k)
    (W : Vec n → Vec (n+1)) (hw : InjOn W U)
    (F : (ℝ → ℝ) → ℝ → ℝ) (hl : LocalBackground F) (c : ℝ) (hc : c ≠ 0)
    (E : Vec n → P) (he : ContDiffOn ℝ 1 E U) (D : P → ℝ → ℝ)
    (h : ∀ w ∈ U, ∃ a v q p, Evolution k (W w) m c F a v q p ∧ a =ᶠ[𝓝 0] D (E w)) :
    n ≤ Module.finrank ℝ P := by
  apply dimension_bound ho hn E he
  intro w hx z hz e
  obtain ⟨a,v,q,p,ha,ea⟩ := h w hx
  obtain ⟨b,t,r,s,hb,eb⟩ := h z hz
  rw [e] at ea
  exact hw hx hz (ha.rigidity hb hk hl hc (ea.trans eb.symm))

/-- Exact compression would have to retain at least as many real coordinates
as there are free, positive occupation parameters. -/
theorem local_dimension {U : Set (Vec n)} (ho : IsOpen U) (hn : U.Nonempty)
    (hm : m ≠ 0) (E : Vec n → P) (he : ContDiffOn ℝ 1 E U) (D : P → ℝ → ℝ)
    (h : ∀ w ∈ U, Realizes m K L u w (D (E w))) :
    n ≤ Module.finrank ℝ P := by
  apply dimension_bound ho hn E he
  intro w hw z hz e
  have ha := h w hw
  rw [e] at ha
  exact realizes_separate hm ha (h z hz) EventuallyEq.rfl

theorem no_exact_code (hm : m ≠ 0) (hc : 0 < capacity K L u)
    (E : Vec n → P) (he : ContDiffOn ℝ 1 E (patch n m K L u))
    (hd : Module.finrank ℝ P < n) (D : P → ℝ → ℝ) :
    ¬ ∀ w ∈ patch n m K L u, Realizes m K L u w (D (E w)) := by
  intro h
  exact (not_le.mpr hd) (local_dimension (patch_open _ _ _ _ _) (patch_nonempty n hm hc)
    hm E he D h)

/-- Even allowing both algorithms to depend on the number of modes does
not produce a uniform finite-dimensional closure. -/
theorem no_uniform_closure (P : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] (hm : m ≠ 0) (hc : 0 < capacity K L u) :
    ¬ ∀ N : ℕ, ∃ (E : Vec N → P) (D : P → ℝ → ℝ), ContDiffOn ℝ 1 E (patch N m K L u) ∧
      ∀ w ∈ patch N m K L u, Realizes m K L u w (D (E w)) := by
  intro h
  obtain ⟨E,D,he,hr⟩ := h (Module.finrank ℝ P + 1)
  exact no_exact_code hm hc E he (Nat.lt_succ_self _) D hr

/-- No parameters, analytic inputs, or dimension hypotheses remain
in this instance. The initial scale and expansion rate are both one. -/
theorem normalized_no_closure (d : ℕ) :
    ¬ ∃ (E : Vec (d+1) → Vec d) (D : Vec d → ℝ → ℝ),
      ContDiffOn ℝ 1 E (patch (d+1) 1 0 0 1) ∧
      ∀ w ∈ patch (d+1) 1 0 0 1, Realizes 1 0 0 1 w (D (E w)) := by
  rintro ⟨E,D,he,hr⟩
  exact no_exact_code one_ne_zero (by norm_num [capacity] : 0 < capacity 0 0 1)
    E he (by simp [Vec]) D hr

/-- The lower bound is attained by the free occupations themselves.
An arbitrary choice of solutions gives the matching decoder. -/
theorem exact_dimension (n : ℕ) (m K L u : ℝ) :
    ∃ (E : Vec n → Vec n) (D : Vec n → ℝ → ℝ), ContDiff ℝ 1 E ∧
      ∀ w, Realizes m K L u w (D (E w)) := by
  choose D hD using fun w : Vec n => realization m K L u w
  exact ⟨id, D, contDiff_id, hD⟩

/-- Every deficient code has a collision on each open subpatch.
The two solutions disagree arbitrarily close to the common initial time. -/
theorem distinguishable_collision {U : Set (Vec n)} (ho : IsOpen U) (hn : U.Nonempty)
    (hs : U ⊆ patch n m K L u) (hm : m ≠ 0)
    (E : Vec n → P) (he : ContDiffOn ℝ 1 E U) (hd : Module.finrank ℝ P < n) :
    ∃ w ∈ U, ∃ z ∈ U, w ≠ z ∧ E w = E z ∧
      (∀ i, 0 < weights m K L u w i) ∧ (∀ i, 0 < weights m K L u z i) ∧
      ∃ a b, Realizes m K L u w a ∧ Realizes m K L u z b ∧
        ∀ ε > (0 : ℝ), ∃ t : ℝ, |t| < ε ∧ a t ≠ b t := by
  obtain ⟨w,hw,z,hz,hne,e⟩ := collision ho hn E he hd
  obtain ⟨a,ha⟩ := realization m K L u w
  obtain ⟨b,hb⟩ := realization m K L u z
  exact ⟨w,hw,z,hz,hne,e,weights_positive hm (hs hw), weights_positive hm (hs hz),
    a,b,ha,hb,arbitrarily_close hm ha hb hne⟩

/-- Concrete common-time version with positive weights and the original
Friedmann constraint. The constraint is a local identity. -/
theorem constrained_irreducibility (n : ℕ) (hm : m ≠ 0) (hc : 0 < capacity K L u) :
    ∃ U : Set (Vec n), IsOpen U ∧ U.Nonempty ∧ U ⊆ patch n m K L u ∧
      ∃ ε > (0 : ℝ), ∃ X : Vec n → ℝ → Phase (Fin (n+1)),
        (∀ w ∈ U, (∀ i, 0 < weights m K L u w i) ∧
          X w 0 = initial u (weights m K L u w) ∧
          (∀ t ∈ Ioo (-ε) ε, HasDerivAt (X w) (rhs (freq n) m K L (X w t)) t) ∧
          ∀ᶠ t in 𝓝 (0 : ℝ), 0 < scale (X w) t ∧
            QBIR22.constraint (scale (X w) t) (speed (X w) t) K L 6
              (QBIR24.density (scale (X w) t) (total (freq n) (weights m K L u w) m (X w) t)) = 0) ∧
        (∀ d : ℕ, ∀ (E : Vec n → Vec d) (D : Vec d → ℝ → ℝ),
          ContDiffOn ℝ 1 E U → (∀ w ∈ U, scale (X w) =ᶠ[𝓝 0] D (E w)) → n ≤ d) := by
  classical
  obtain ⟨w,hw⟩ := patch_nonempty n hm hc
  obtain ⟨U,ho,hwU,hs,ε,hε,hx⟩ := QBIR37Chart.common_time hw
  choose! X hX hX' using hx
  have horb (z : Vec n) (hz : z ∈ U) : Orbit (freq n) (weights m K L u z) m K L u (X z) :=
    ⟨hX z hz, Filter.eventually_of_mem (Ioo_mem_nhds (neg_lt_zero.mpr hε) hε) (hX' z hz)⟩
  refine ⟨U,ho,⟨w,hwU⟩,hs,ε,hε,X,?_,?_⟩
  · intro z hz
    have h := horb z hz
    exact ⟨weights_positive hm (hs hz), h.init, hX' z hz,
      h.scale_positive.and (h.friedmann (weights_energy hm z))⟩
  · intro d E D he hd
    have h : ∀ z ∈ U, Realizes m K L u z (D (E z)) :=
      fun z hz => ⟨X z, horb z hz, hd z hz⟩
    simpa [Vec] using local_dimension ho ⟨w,hwU⟩ hm E he D h

end QBIR37

namespace QBIR37Adaptive
open QBIR37Chart QBIR37Flow Set Filter
open scoped Topology BigOperators

/-- A transcript of d sequential real queries. Once a previous answer is
fixed, the next query is C¹ in the original unknown. Selection as a function
of the previous answers is completely unrestricted. -/
def Admissible {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    (d : ℕ) → (X → Vec d) → Prop
  | 0, _ => True
  | d+1, E => ContDiff ℝ 1 (fun x => E x 0) ∧
      ∀ b : ℝ, ∃ Q : X → Vec d, Admissible d Q ∧
        ∀ x, E x 0 = b → ∀ i : Fin d, E x i.succ = Q x i

/-- Ordinary C¹ maps are a special case. -/
theorem of_smooth {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (d : ℕ)
    (E : X → Vec d) (he : ContDiff ℝ 1 E) : Admissible d E := by
  induction d with
  | zero => exact True.intro
  | succ d ih =>
    rw [Admissible]
    refine ⟨contDiff_pi.mp he 0, fun _ => ⟨fun x i => E x i.succ, ?_, fun _ _ _ => rfl⟩⟩
    exact ih _ (contDiff_pi.mpr fun i => contDiff_pi.mp he i.succ)

/-- The chart is carried through the induction. At each step the preceding
answers become constant on the new chart, so discontinuous branching cannot
restore the lost dimension. -/
theorem adaptive_rank {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (d : ℕ) :
    ∀ (E : X → Vec d), Admissible d E →
      ∀ {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
        (U : Set Y), IsOpen U → U.Nonempty → ∀ g : Y → X,
        (∀ x ∈ U, ContDiffAt ℝ 1 g x) → InjOn (E ∘ g) U → Module.finrank ℝ Y ≤ d := by
  induction d with
  | zero =>
    intro E _ Y _ _ _ U ho hu g _ hi
    exact QBIR37Dimension.open_singleton_rank U ho hu fun _ hx _ hy =>
      hi hx hy (funext fun i => Fin.elim0 i)
  | succ d ih =>
    intro E he Y _ _ _ U ho hu g hg hi
    rw [Admissible] at he
    obtain ⟨K, j, S, b, hr, hs, hn, hj, h⟩ := QBIR37Dimension.scalar_slice U ho hu
      (fun x => E (g x) 0) (fun x hx => he.1.contDiffAt.comp x (hg x hx))
    obtain ⟨Q,hq,hb⟩ := he.2 b
    have hdim : Module.finrank ℝ K ≤ d := by
      apply ih Q hq S hs hn (g ∘ j)
      · exact fun y hy => (hg _ (h y hy).1).comp y (h y hy).2.1
      · intro y hy z hz e
        apply hj
        apply hi (h y hy).1 (h z hz).1
        funext i
        refine Fin.cases ?_ (fun l => ?_) i
        · exact (h y hy).2.2.trans (h z hz).2.2.symm
        · exact (hb _ (h y hy).2.2 l).trans ((congrFun e l).trans (hb _ (h z hz).2.2 l).symm)
    omega

variable {n d : ℕ} {m K L u : ℝ}

theorem adaptive_collision {U : Set (Vec n)} (ho : IsOpen U) (hn : U.Nonempty)
    (E : Vec n → Vec d) (he : Admissible d E) (hd : d < n) :
    ∃ w ∈ U, ∃ z ∈ U, w ≠ z ∧ E w = E z := by
  by_contra h
  have hi : InjOn (E ∘ id) U := by
    intro w hw z hz e
    exact Classical.byContradiction fun hne => h ⟨w, hw, z, hz, hne, e⟩
  have hh : n ≤ d := by
    simpa [Vec] using adaptive_rank d E he U ho hn id (fun _ _ => contDiffAt_id) hi
  exact (not_le.mpr hd) hh

theorem no_adaptive_closure (hm : m ≠ 0) (hc : 0 < capacity K L u)
    (E : Vec n → Vec d) (he : Admissible d E) (hd : d < n) (D : Vec d → ℝ → ℝ) :
    ∃ w ∈ patch n m K L u, ¬ Realizes m K L u w (D (E w)) := by
  obtain ⟨w,hw,z,hz,hne,heq⟩ := adaptive_collision (patch_open _ _ _ _ _)
    (patch_nonempty n hm hc) E he hd
  by_cases h : Realizes m K L u w (D (E w))
  · refine ⟨z,hz,fun h' => hne ?_⟩
    rw [heq] at h
    exact realizes_separate hm h h' EventuallyEq.rfl
  · exact ⟨w,hw,h⟩

/-- A concrete nonlinear or linear statistic can access the compensating
weight too. Pullback to the free coordinates preserves its regularity. -/
theorem smooth_weights (n : ℕ) (m K L u : ℝ) :
    ContDiff ℝ 1 (weights (n := n) m K L u) := by
  apply contDiff_pi.mpr
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [weights, Fin.cons_zero, QBIR23.compensated]
    fun_prop
  · simp only [weights_tail]
    fun_prop

theorem full_occupation_obstruction (hm : m ≠ 0) (hc : 0 < capacity K L u)
    (E : Vec (n+1) → Vec d) (he : Admissible d E) (hd : d < n) (D : Vec d → ℝ → ℝ) :
    ¬ ∀ w ∈ patch n m K L u, Realizes m K L u w (D (E (weights m K L u w))) := by
  intro h
  have hi : InjOn (E ∘ weights m K L u) (patch n m K L u) := by
    intro w hw z hz e
    have hr := h w hw
    change E (weights m K L u w) = E (weights m K L u z) at e
    rw [e] at hr
    exact realizes_separate hm hr (h z hz) EventuallyEq.rfl
  have hdim := adaptive_rank d E he _ (patch_open _ _ _ _ _) (patch_nonempty n hm hc)
    (weights m K L u) (fun _ _ => (smooth_weights n m K L u).contDiffAt) hi
  exact (not_le.mpr hd) (by simpa [Vec] using hdim)

/-- Any fixed list of spectral probes, including the zero mode. -/
def probes (B : Fin d → Vec (n+1)) (w : Vec (n+1)) (j : Fin d) : ℝ :=
  ∑ i, w i * B j i

theorem probes_smooth (B : Fin d → Vec (n+1)) : ContDiff ℝ 1 (probes B) := by
  unfold probes
  fun_prop

theorem same_probes (hm : m ≠ 0) (hc : 0 < capacity K L u)
    (B : Fin d → Vec (n+1)) (hd : d < n) :
    ∃ w ∈ patch n m K L u, ∃ z ∈ patch n m K L u, w ≠ z ∧
      probes B (weights m K L u w) = probes B (weights m K L u z) ∧
      (∀ i, 0 < weights m K L u w i) ∧ (∀ i, 0 < weights m K L u z i) ∧
      ∃ a b, Realizes m K L u w a ∧ Realizes m K L u z b ∧
        ∀ ε > (0 : ℝ), ∃ t : ℝ, |t| < ε ∧ a t ≠ b t := by
  have hdim : Module.finrank ℝ (Vec d) < n := by simpa [Vec] using hd
  exact QBIR37.distinguishable_collision (patch_open _ _ _ _ _) (patch_nonempty n hm hc)
    (Set.Subset.refl _) hm (probes B ∘ weights m K L u)
    ((probes_smooth B).comp (smooth_weights n m K L u)).contDiffOn hdim

/-- Finite power moments of arbitrarily chosen orders cannot close the
system, even with identical geometric Cauchy data and total energy. -/
theorem finite_moment_failure (d : ℕ) (orders : Fin d → ℕ) :
    ∃ w ∈ patch (d+1) 1 0 0 1, ∃ z ∈ patch (d+1) 1 0 0 1,
      (∀ j, (∑ i, weights 1 0 0 1 w i * spectrum (freq (d+1)) i ^ orders j) =
            ∑ i, weights 1 0 0 1 z i * spectrum (freq (d+1)) i ^ orders j) ∧
      ∃ a b, Realizes 1 0 0 1 w a ∧ Realizes 1 0 0 1 z b ∧
        ∀ ε > (0 : ℝ), ∃ t : ℝ, |t| < ε ∧ a t ≠ b t := by
  obtain ⟨w,hw,z,hz,_,he,_,_,hr⟩ := same_probes (n := d+1) one_ne_zero
    (by norm_num [capacity] : 0 < capacity 0 0 1)
    (fun j i => spectrum (freq (d+1)) i ^ orders j) (Nat.lt_succ_self d)
  exact ⟨w,hw,z,hz,fun j => congrFun he j,hr⟩

end QBIR37Adaptive

namespace QBIR37Limit
open QBIR37Modes QBIR37Chart Filter Set
open scoped Topology BigOperators

/-- Local equality implies equality of every time derivative at each point
of one common neighborhood, even for unbounded cutoff orders. -/
theorem common_jets {a b : ℝ → ℝ} (he : a =ᶠ[𝓝 0] b) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ j, iteratedDeriv j a t = iteratedDeriv j b t := by
  filter_upwards [he.eventuallyEq_nhds] with t ht
  have aux : ∀ j, iteratedDeriv j a =ᶠ[𝓝 t] iteratedDeriv j b := by
    intro j
    induction j with
    | zero => simpa only [iteratedDeriv_zero] using ht
    | succ j ih => rw [iteratedDeriv_succ, iteratedDeriv_succ]; exact ih.deriv
  exact fun j => (aux j).self_of_nhds

def JointLocal (R : ℕ → (ℝ → ℝ) → ℝ → ℝ) : Prop :=
  ∀ a b : ℝ → ℝ, a =ᶠ[𝓝 0] b → ∀ᶠ t in 𝓝 (0 : ℝ), ∀ N, R N a t = R N b t

theorem jet_local (C : ℕ → ℝ → (ℕ → ℝ) → ℝ) :
    JointLocal (fun N a t => C N t (fun j => iteratedDeriv j a t)) := by
  intro a b h
  filter_upwards [common_jets h] with t ht
  intro N
  exact congrArg (C N t) (funext ht)

theorem joint_sub {R C : ℕ → (ℝ → ℝ) → ℝ → ℝ} (hr : JointLocal R) (hc : JointLocal C) :
    JointLocal (fun N a t => R N a t - C N a t) := by
  intro a b h
  filter_upwards [hr a b h, hc a b h] with t ht hs
  intro N
  rw [ht N, hs N]

theorem limit_local (R : ℕ → (ℝ → ℝ) → ℝ → ℝ) (F : (ℝ → ℝ) → ℝ → ℝ)
    (hr : JointLocal R)
    (ht : ∀ a, ∀ᶠ t in 𝓝 (0 : ℝ), Tendsto (fun N => R N a t) atTop (𝓝 (F a t))) :
    LocalBackground F := by
  intro a b e
  filter_upwards [hr a b e, ht a, ht b] with t he ha hb
  have hEq : (fun N => R N a t) = (fun N => R N b t) := funext he
  rw [hEq] at ha
  exact tendsto_nhds_unique ha hb

/-- Two individually divergent common pieces may be subtracted before
passing to the limit. Convergence of the difference is enough. -/
theorem subtracted_local (R C : ℕ → (ℝ → ℝ) → ℝ → ℝ) (F : (ℝ → ℝ) → ℝ → ℝ)
    (hr : JointLocal R) (hc : JointLocal C)
    (ht : ∀ a, ∀ᶠ t in 𝓝 (0 : ℝ),
      Tendsto (fun N => R N a t - C N a t) atTop (𝓝 (F a t))) : LocalBackground F :=
  limit_local _ F (joint_sub hr hc) ht

/-- When the full cutoff is common up to a finite mode change, the
renormalized difference is exact. The raw vacuum needs no separate limit. -/
theorem relative_limit (R S C : ℕ → ℝ) (r s x y : ℝ)
    (hr : Tendsto (fun N => R N-C N) atTop (𝓝 r))
    (hs : Tendsto (fun N => S N-C N) atTop (𝓝 s))
    (he : ∀ᶠ N in atTop, R N-S N = x-y) : r-s = x-y := by
    apply QBIR31.cutoff_difference R S C r s (x-y) hr hs
    have hconst : Tendsto (fun _ : ℕ => x-y) atTop (𝓝 (x-y)) := tendsto_const_nhds
    apply hconst.congr'
    filter_upwards [he] with N hN
    exact hN.symm

variable {I : Type*} [Fintype I]

/-- A pairwise version which uses only convergence on the two histories
being compared. Neither a global reference functional nor uniqueness of
the nonlinear field equation is needed. -/
theorem pairwise_rigidity (k w z : I → ℝ) (hk : Function.Injective k)
    (a b v u A B : ℝ → ℝ) (q p r s : I → ℝ → ℝ) (m c : ℝ)
    (hc : c ≠ 0) (ha : a 0 ≠ 0) (he : a =ᶠ[𝓝 0] b)
    (h₁ : Modes k (fun t => m^2*a t^2) q p) (h₂ : Modes k (fun t => m^2*b t^2) r s)
    (hf : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt a (v t) t ∧ HasDerivAt v (A t) t)
    (hg : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt b (u t) t ∧ HasDerivAt u (B t) t)
    (R S C : ℕ → ℝ → ℝ)
    (hR : ∀ᶠ t in 𝓝 (0 : ℝ), Tendsto (fun N => R N t-C N t) atTop (𝓝 (A t)))
    (hS : ∀ᶠ t in 𝓝 (0 : ℝ), Tendsto (fun N => S N t-C N t) atTop (𝓝 (B t)))
    (hd : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ᶠ N in atTop,
      R N t-S N t = c*a t*source w q t-c*b t*source z r t) : w = z := by
  have hv := derivative_germ a b v u he (hf.mono fun _ h => h.1) (hg.mono fun _ h => h.1)
  have hA := derivative_germ v u A B hv (hf.mono fun _ h => h.2) (hg.mono fun _ h => h.2)
  have hn := hf.self_of_nhds.1.continuousAt.eventually_ne ha
  refine h₁.identify h₂ hk ?_ (fun t => 2*m^2*a t*v t) ?_ w z ?_
  · filter_upwards [he] with t ht
    simp only [ht]
  · filter_upwards [hf] with t ht
    exact ((ht.1.pow 2).const_mul (m^2)).congr_deriv (by norm_num; ring)
  · filter_upwards [he, hA, hn, hR, hS, hd] with t ht hAB hnt hr hs hd'
    have h := relative_limit (fun N => R N t) (fun N => S N t) (fun N => C N t)
      _ _ _ _ hr hs hd'
    rw [← ht, hAB, sub_self] at h
    exact mul_left_cancel₀ (mul_ne_zero hc hnt) (sub_eq_zero.mp h.symm)

end QBIR37Limit


#print axioms QBIR37UV.abs_triangle
#print axioms QBIR37UV.abs_difference
#print axioms QBIR37UV.half_gap
#print axioms QBIR37UV.half_inverse
#print axioms QBIR37UV.quotient_decay
#print axioms QBIR37UV.square_decay
#print axioms QBIR37UV.correction_decay
#print axioms QBIR37UV.Trial.decay
#print axioms QBIR37UV.Trial.nonneg
#print axioms QBIR37UV.Trial.summable
#print axioms QBIR37UV.Trial.bound
#print axioms QBIR37UV.Trial.cutoff
#print axioms QBIR37Jets.correction_deriv
#print axioms QBIR37Jets.first_deriv
#print axioms QBIR37Jets.term_bound
#print axioms QBIR37Jets.sum_bound
#print axioms QBIR37Jets.sub_bound
#print axioms QBIR37Jets.correction_bound
#print axioms QBIR37Jets.first_bound
#print axioms QBIR37Jets.second_bound
#print axioms QBIR37Jets.corrected_bounds
#print axioms QBIR37Jets.raw_decay
#print axioms QBIR37Jets.extend_tail
#print axioms QBIR37Jets.raw_radial_limit
#print axioms QBIR37Dimension.open_singleton_rank
#print axioms QBIR37Dimension.unit_direction
#print axioms QBIR37Dimension.graph_injective
#print axioms QBIR37Dimension.regular_slice
#print axioms QBIR37Dimension.scalar_slice
#print axioms QBIR37Dimension.c1_dimension
#print axioms QBIR37Modes.local_constant
#print axioms QBIR37Modes.derivative_germ
#print axioms QBIR37Modes.normalized_unique
#print axioms QBIR37Modes.Modes.change_potential
#print axioms QBIR37Modes.Modes.common
#print axioms QBIR37Modes.Modes.jet_laws
#print axioms QBIR37Modes.Modes.jet_initial
#print axioms QBIR37Modes.source_sub
#print axioms QBIR37Modes.Modes.null_source
#print axioms QBIR37Modes.Modes.identify
#print axioms QBIR37Modes.Evolution.potential_deriv
#print axioms QBIR37Modes.Evolution.same_source
#print axioms QBIR37Modes.Evolution.rigidity
#print axioms QBIR37Flow.rhs_smooth
#print axioms QBIR37Flow.initial_continuous
#print axioms QBIR37Flow.drift_local
#print axioms QBIR37Flow.pair_deriv
#print axioms QBIR37Flow.exists_orbit
#print axioms QBIR37Flow.Orbit.unique
#print axioms QBIR37Flow.Orbit.weights
#print axioms QBIR37Flow.Orbit.modes
#print axioms QBIR37Flow.Orbit.evolution
#print axioms QBIR37Flow.Orbit.scale_positive
#print axioms QBIR37Flow.Orbit.identify
#print axioms QBIR37Flow.Orbit.initial_energy
#print axioms QBIR37Flow.Orbit.energy_derivative
#print axioms QBIR37Flow.Orbit.balance_derivative
#print axioms QBIR37Flow.Orbit.conservation
#print axioms QBIR37Flow.Orbit.friedmann
#print axioms QBIR37Chart.distinct
#print axioms QBIR37Chart.weights_tail
#print axioms QBIR37Chart.weights_injective
#print axioms QBIR37Chart.weights_continuous
#print axioms QBIR37Chart.patch_open
#print axioms QBIR37Chart.patch_nonempty
#print axioms QBIR37Chart.weights_positive
#print axioms QBIR37Chart.weights_energy
#print axioms QBIR37Chart.realization
#print axioms QBIR37Chart.realizes_unique
#print axioms QBIR37Chart.realizes_separate
#print axioms QBIR37Chart.realizes_iff
#print axioms QBIR37Chart.arbitrarily_close
#print axioms QBIR37Chart.common_time
#print axioms QBIR37Chart.physical_family
#print axioms QBIR37.dimension_bound
#print axioms QBIR37.collision
#print axioms QBIR37.background_dimension
#print axioms QBIR37.local_dimension
#print axioms QBIR37.no_exact_code
#print axioms QBIR37.no_uniform_closure
#print axioms QBIR37.normalized_no_closure
#print axioms QBIR37.exact_dimension
#print axioms QBIR37.distinguishable_collision
#print axioms QBIR37.constrained_irreducibility
#print axioms QBIR37Adaptive.of_smooth
#print axioms QBIR37Adaptive.adaptive_rank
#print axioms QBIR37Adaptive.adaptive_collision
#print axioms QBIR37Adaptive.no_adaptive_closure
#print axioms QBIR37Adaptive.smooth_weights
#print axioms QBIR37Adaptive.full_occupation_obstruction
#print axioms QBIR37Adaptive.probes_smooth
#print axioms QBIR37Adaptive.same_probes
#print axioms QBIR37Adaptive.finite_moment_failure
#print axioms QBIR37Limit.common_jets
#print axioms QBIR37Limit.jet_local
#print axioms QBIR37Limit.joint_sub
#print axioms QBIR37Limit.limit_local
#print axioms QBIR37Limit.subtracted_local
#print axioms QBIR37Limit.relative_limit
#print axioms QBIR37Limit.pairwise_rigidity


namespace QBIR38
open Filter Set
open scoped Topology BigOperators

/-- Difference of inverse powers, with a common positive lower bound. -/
theorem inverse_gap (x y b : ℝ) (hb : 0 < b) (hx : b ≤ x) (hy : b ≤ y) :
    |1/x-1/y| ≤ |x-y|/b^2 := by
  have xp := hb.trans_le hx
  have yp := hb.trans_le hy
  rw [show 1/x-1/y = (y-x)/(x*y) by field_simp, abs_div,
    abs_of_pos (mul_pos xp yp), abs_sub_comm y x]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos hb)
    (by simpa [pow_two] using mul_le_mul hx hy hb.le xp.le)

theorem product_gap (x y u v A B D E : ℝ) (hx : |x| ≤ A) (hv : |v| ≤ B)
    (hd : |u-v| ≤ D) (he : |x-y| ≤ E) : |x*u-y*v| ≤ A*D+B*E := by
  rw [show x*u-y*v = x*(u-v)+v*(x-y) by ring]
  refine (QBIR37UV.abs_triangle _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul hx hd (abs_nonneg _) ((abs_nonneg _).trans hx))
    (mul_le_mul hv he (abs_nonneg _) ((abs_nonneg _).trans hv))

theorem square_gap (x y A D : ℝ) (hx : |x| ≤ A) (hy : |y| ≤ A)
    (hd : |x-y| ≤ D) : |x^2-y^2| ≤ 2*A*D := by
  rw [show x^2-y^2 = (x+y)*(x-y) by ring, abs_mul]
  apply mul_le_mul _ hd (abs_nonneg _) (by linarith [(abs_nonneg x).trans hx])
  exact (QBIR37UV.abs_triangle _ _).trans (by linarith)

/-- A weighted summable majorant controls both the limit and its variation. -/
theorem sum_factor (C : ℝ) :
    (∑' n : ℕ, C/((n : ℝ)+1)^2) = C*(∑' n : ℕ, 1/((n : ℝ)+1)^2) := by
  simp_rw [div_eq_mul_inv, one_mul]
  exact tsum_mul_left

def mass : ℝ := ∑' n : ℕ, 1/((n : ℝ)+1)^2

theorem mass_nonneg : 0 ≤ mass := by
  unfold mass
  exact tsum_nonneg fun _ => by positivity

variable {G : Type*} [MetricSpace G]

def UV (r : G → ℝ → ℝ) (a : G) : ℝ := ∑' n, QBIR34.shell (r a) n

omit [MetricSpace G] in
theorem uv_bound (r : G → ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hr : ∀ a k, 1 ≤ k → |r a k| ≤ C/k^4) (a : G) : |UV r a| ≤ C*mass := by
  unfold UV mass
  rw [← sum_factor]
  exact QBIR33.radial_shell_sum_bound _ _ (QBIR34.shell_bound _ C hC (hr a))

theorem uv_lipschitz (r : G → ℝ → ℝ) (C L : ℝ) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hc : ∀ a, Continuous (r a))
    (hr : ∀ a k, 1 ≤ k → |r a k| ≤ C/k^4)
    (hd : ∀ a b k, 1 ≤ k → |r a k-r b k| ≤ L*dist a b/k^4) (a b : G) :
    |UV r a-UV r b| ≤ (L*mass)*dist a b := by
  unfold UV
  rw [← (QBIR34.shell_summable _ C hC (hr a)).tsum_sub (QBIR34.shell_summable _ C hC (hr b))]
  calc
    _ ≤ ∑' n : ℕ, (L*dist a b)/((n : ℝ)+1)^2 := by
      apply QBIR33.radial_shell_sum_bound
      intro n
      rw [QBIR34.shell_sub _ _ (hc a) (hc b)]
      exact QBIR34.shell_bound _ _ (mul_nonneg hL dist_nonneg) (hd a b) n
    _ = _ := by rw [sum_factor]; unfold mass; ring

omit [MetricSpace G] in
theorem uv_cutoff (r : G → ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hc : ∀ a, Continuous (r a)) (hr : ∀ a k, 1 ≤ k → |r a k| ≤ C/k^4) (a : G) :
    Tendsto (fun N : ℕ => ∫ k in (1 : ℝ)..((N : ℝ)+1), k^2*r a k) atTop (𝓝 (UV r a)) := by
  simp_rw [QBIR34.cutoff_shells (r a) (hc a)]
  exact (QBIR34.shell_summable _ C hC (hr a)).hasSum.tendsto_sum_nat

/-- The infrared interval is finite and needs no ultraviolet decay. -/
def IR (r : G → ℝ → ℝ) (a : G) := ∫ k in (0 : ℝ)..1, k^2*r a k

omit [MetricSpace G] in
theorem ir_bound (r : G → ℝ → ℝ) (B : ℝ) (_hB : 0 ≤ B)
    (hr : ∀ a k, 0 ≤ k → k ≤ 1 → |r a k| ≤ B) (a : G) : |IR r a| ≤ B := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := 1) (f := fun k : ℝ => k^2*r a k) (C := B) (fun k hk => by
      rw [Set.uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hk
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg k)]
      have hs : k^2 ≤ 1 := by nlinarith [mul_nonneg hk.1.le (sub_nonneg.mpr hk.2)]
      simpa using mul_le_mul hs (hr a k hk.1.le hk.2) (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1))
  simpa [IR, Real.norm_eq_abs] using h

omit [MetricSpace G] in
theorem ir_sub (r : G → ℝ → ℝ) (hc : ∀ a, Continuous (r a)) (a b : G) :
    IR r a-IR r b = ∫ k in (0 : ℝ)..1, k^2*(r a k-r b k) := by
  unfold IR
  have h1 : Continuous (fun k : ℝ => k^2*r a k) := (continuous_id.pow 2).mul (hc a)
  have h2 : Continuous (fun k : ℝ => k^2*r b k) := (continuous_id.pow 2).mul (hc b)
  rw [← intervalIntegral.integral_sub (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro k _
  ring

theorem ir_lipschitz (r : G → ℝ → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hc : ∀ a, Continuous (r a))
    (hd : ∀ a b k, 0 ≤ k → k ≤ 1 → |r a k-r b k| ≤ L*dist a b) (a b : G) :
    |IR r a-IR r b| ≤ L*dist a b := by
  rw [ir_sub r hc]
  exact ir_bound (fun (_ : G) k => r a k-r b k) _ (mul_nonneg hL dist_nonneg)
    (fun _ k hk h1 => hd a b k hk h1) a

def source (r : G → ℝ → ℝ) (g : G → ℝ) (a : G) := IR r a+UV r a+g a

omit [MetricSpace G] in
theorem source_bound (r : G → ℝ → ℝ) (g : G → ℝ) (B C H : ℝ)
    (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hi : ∀ a k, 0 ≤ k → k ≤ 1 → |r a k| ≤ B)
    (hu : ∀ a k, 1 ≤ k → |r a k| ≤ C/k^4) (hg : ∀ a, |g a| ≤ H) (a : G) :
    |source r g a| ≤ B+C*mass+H := by
  unfold source
  exact (QBIR37UV.abs_triangle _ _).trans (add_le_add
    ((QBIR37UV.abs_triangle _ _).trans (add_le_add (ir_bound r B hB hi a) (uv_bound r C hC hu a))) (hg a))

theorem source_lipschitz (r : G → ℝ → ℝ) (g : G → ℝ) (C L M H : ℝ)
    (hC : 0 ≤ C) (hL : 0 ≤ L) (hM : 0 ≤ M) (hc : ∀ a, Continuous (r a))
    (hu : ∀ a k, 1 ≤ k → |r a k| ≤ C/k^4)
    (hi : ∀ a b k, 0 ≤ k → k ≤ 1 → |r a k-r b k| ≤ L*dist a b)
    (hd : ∀ a b k, 1 ≤ k → |r a k-r b k| ≤ M*dist a b/k^4)
    (hg : ∀ a b, |g a-g b| ≤ H*dist a b) (a b : G) :
    |source r g a-source r g b| ≤ (L+M*mass+H)*dist a b := by
  unfold source
  rw [show IR r a+UV r a+g a-(IR r b+UV r b+g b) =
    (IR r a-IR r b)+(UV r a-UV r b)+(g a-g b) by ring]
  calc
    _ ≤ L*dist a b+(M*mass)*dist a b+H*dist a b :=
      (QBIR37UV.abs_triangle _ _).trans (add_le_add
        ((QBIR37UV.abs_triangle _ _).trans (add_le_add (ir_lipschitz r L hL hc hi a b)
          (uv_lipschitz r C M hC hM hc hu hd a b))) (hg a b))
    _ = _ := by ring

end QBIR38

#print axioms QBIR38.inverse_gap
#print axioms QBIR38.product_gap
#print axioms QBIR38.square_gap
#print axioms QBIR38.sum_factor
#print axioms QBIR38.mass_nonneg
#print axioms QBIR38.uv_bound
#print axioms QBIR38.uv_lipschitz
#print axioms QBIR38.uv_cutoff
#print axioms QBIR38.ir_bound
#print axioms QBIR38.ir_sub
#print axioms QBIR38.ir_lipschitz
#print axioms QBIR38.source_bound
#print axioms QBIR38.source_lipschitz


namespace QBIR39
open Set Filter
open scoped Topology

/-- Short-time evolution with a bounded, Lipschitz renormalized source. -/
theorem short_time (B L R : ℝ) (hB : 0 ≤ B) (hL : 0 ≤ L) (hR : 0 < R) :
    ∃ T : ℝ, 0 < T ∧ T*B ≤ R ∧ T*L < 1 := by
  let T := min (R/(B+1)) (1/(L+1)) / 2
  have hb : 0 < B+1 := by linarith
  have hl : 0 < L+1 := by linarith
  have ht : 0 < T := div_pos (lt_min (div_pos hR hb) (div_pos zero_lt_one hl)) (by norm_num)
  have h1 : T ≤ R/(B+1)/2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have h2 : T ≤ 1/(L+1)/2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have e1 : T*(B+1) ≤ R/2 := by
    apply (le_div_iff₀ hb).1
    calc
      T ≤ R/(B+1)/2 := h1
      _ = (R/2)/(B+1) := by ring
  have e2 : T*(L+1) ≤ 1/2 := by
    apply (le_div_iff₀ hl).1
    calc
      T ≤ 1/(L+1)/2 := h2
      _ = (1/2)/(L+1) := by ring
  exact ⟨T, ht, by nlinarith, by nlinarith⟩

variable {G : Type*} [MetricSpace G] [CompleteSpace G]

/-- A uniform evolution estimate and source bound give actual fixed points. -/
theorem source_fixed_point (F : G → G) (S : G → ℝ) (x : G) (R T B L : ℝ)
    (hR : 0 ≤ R) (hT : 0 ≤ T) (hL : 0 ≤ L) (hb : T*B ≤ R) (hq : T*L < 1)
    (hs : ∀ y, |S y| ≤ B) (hl : ∀ y z, |S y-S z| ≤ L*dist y z)
    (hm : ∀ y, dist (F y) x ≤ T*|S y|)
    (hc : ∀ y z, dist (F y) (F z) ≤ T*|S y-S z|) :
    ∃ y ∈ Metric.closedBall x R, F y = y := by
  apply QBIR28.closed_ball_fixed_point F x R (T*L) hR (mul_nonneg hT hL) hq
  · intro y _
    exact (hm y).trans ((mul_le_mul_of_nonneg_left (hs y) hT).trans hb)
  · intro y _ z _
    exact (hc y z).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hl y z) hT)

/- Uniform cutoff error propagates through the nonlinear fixed point. -/
omit [CompleteSpace G] in
theorem cutoff_solution_error (F H : G → G) (a b : G) (q E : ℝ)
    (hq : q < 1) (ha : F a = a) (hb : H b = b)
    (hc : ∀ y z, dist (F y) (F z) ≤ q*dist y z)
    (he : dist (F b) (H b) ≤ E) : dist a b ≤ E/(1-q) := by
  have h : dist a b ≤ q*dist a b+E := calc
    dist a b = dist (F a) (H b) := by rw [ha,hb]
    _ ≤ dist (F a) (F b)+dist (F b) (H b) := dist_triangle _ _ _
    _ ≤ _ := add_le_add (hc a b) he
  exact (le_div_iff₀ (sub_pos.mpr hq)).2 (by linarith)

/- The same geometry cannot solve two separated source equations. -/
omit [CompleteSpace G] [MetricSpace G] in
theorem source_separation {P : Type*} (S : G → P → ℝ) (E : G → ℝ)
    (A : P → G) (he : ∀ p, E (A p) = S (A p) p)
    (hs : ∀ y, Function.Injective (S y)) : Function.Injective A := by
  intro p r h
  apply hs (A p)
  calc
    S (A p) p = E (A p) := (he p).symm
    _ = E (A r) := congrArg E h
    _ = S (A r) r := he r
    _ = S (A p) r := by rw [h]

/- Fixed-point uniqueness does not require differentiability. -/
omit [CompleteSpace G] in
theorem solution_unique (F : G → G) (a b : G) (q : ℝ) (hq : q < 1)
    (ha : F a = a) (hb : F b = b)
    (hc : dist (F a) (F b) ≤ q*dist a b) : a = b := by
  rw [ha,hb] at hc
  by_contra hne
  have hp : 0 < dist a b := dist_pos.mpr hne
  nlinarith [mul_pos (sub_pos.mpr hq) hp]

end QBIR39

#print axioms QBIR39.short_time
#print axioms QBIR39.source_fixed_point
#print axioms QBIR39.cutoff_solution_error
#print axioms QBIR39.source_separation
#print axioms QBIR39.solution_unique


namespace QBIR40
open Set
open QBIR37Chart

/-- A common time and invariant ball follow from the integrated source estimates.
The source separation hypothesis concerns fixed points, not arbitrary backgrounds. -/
theorem common_source_family {P G : Type*} [MetricSpace G] [CompleteSpace G]
    (F : ℝ → P → G → G) (S : P → G → ℝ) (x : G) (R B L : ℝ)
    (hR : 0 < R) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hb : ∀ p y, |S p y| ≤ B)
    (hl : ∀ p y z, |S p y-S p z| ≤ L*dist y z)
    (hm : ∀ T > 0, ∀ p y, dist (F T p y) x ≤ T*|S p y|)
    (hc : ∀ T > 0, ∀ p y z, dist (F T p y) (F T p z) ≤ T*|S p y-S p z|)
    (hs : ∀ T > 0, ∀ p r y, F T p y = y → F T r y = y → p = r) :
    ∃ T > 0, ∃ A : P → G, Function.Injective A ∧
      ∀ p, A p ∈ Metric.closedBall x R ∧ F T p (A p) = A p ∧
        ∀ y ∈ Metric.closedBall x R, F T p y = y → y = A p := by
  obtain ⟨T, ht, htb, htl⟩ := QBIR39.short_time B L R hB hL hR
  refine ⟨T, ht, QBIR29.common_injective_fixed_points (F T) x R (T*L)
    hR.le (mul_nonneg ht.le hL) htl ?_ ?_ ?_⟩
  · intro p y _
    exact Metric.mem_closedBall.mpr ((hm T ht p y).trans
      ((mul_le_mul_of_nonneg_left (hb p y) ht.le).trans htb))
  · intro p y z _ _
    exact (hc T ht p y z).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hl p y z) ht.le)
  · intro p r y _ hy hz
    exact hs T ht p r y hy hz

/-- Any exact decoder of an injective solution family must preserve dimension. -/
theorem exact_family_dimension {n : ℕ} {G P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (U : Set (Vec n)) (ho : IsOpen U) (hn : U.Nonempty)
    (A : Vec n → G) (ha : Set.InjOn A U)
    (E : Vec n → P) (he : ContDiffOn ℝ 1 E U) (D : P → G)
    (hd : ∀ w ∈ U, D (E w) = A w) : n ≤ Module.finrank ℝ P := by
  apply QBIR37.dimension_bound ho hn E he
  intro w hw z hz h
  apply ha hw hz
  rw [← hd w hw, ← hd z hz, h]

/-- Explicit failure of exact reconstruction for every lower-dimensional encoder. -/
theorem exact_family_failure {n : ℕ} {G P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (U : Set (Vec n)) (ho : IsOpen U) (hn : U.Nonempty)
    (A : Vec n → G) (ha : Set.InjOn A U)
    (E : Vec n → P) (he : ContDiffOn ℝ 1 E U) (hd : Module.finrank ℝ P < n) :
    ∃ w ∈ U, ∃ z ∈ U, E w = E z ∧ A w ≠ A z := by
  obtain ⟨w, hw, z, hz, hne, h⟩ := QBIR37.collision ho hn E he hd
  exact ⟨w, hw, z, hz, h, fun e => hne (ha hw hz e)⟩

end QBIR40

#print axioms QBIR40.common_source_family
#print axioms QBIR40.exact_family_dimension
#print axioms QBIR40.exact_family_failure


namespace QBIR41
open Set

-- Direct transfer from FHT, lines 130524–130554 of the supplied source.
theorem primitive_le {u u' D δ : ℝ → ℝ} {t : ℝ} (du : ∀ s, HasDerivAt u (u' s) s)
    (dD : ∀ s, HasDerivAt D (δ s) s) (u0 : u 0 = 0) (D0 : D 0 = 0) (ht : 0 ≤ t)
    (h : ∀ s ∈ Icc 0 t, |u' s| ≤ δ s) : |u t| ≤ D t := by
  have z0 : (0 : ℝ) ∈ Icc 0 t := ⟨le_refl _, ht⟩
  have tt : t ∈ Icc 0 t := ⟨ht, le_refl _⟩
  have sub : ∀ s ∈ interior (Icc 0 t), s ∈ Icc 0 t := fun s hs => interior_subset hs
  have mono : ∀ w w' : ℝ → ℝ, (∀ s, HasDerivAt w (w' s) s) → (∀ s ∈ Icc 0 t, 0 ≤ w' s) →
      w 0 ≤ w t := by
    intro w w' dw hw
    exact monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      (fun s _ => (dw s).continuousAt.continuousWithinAt)
      (fun s _ => (dw s).differentiableAt.differentiableWithinAt)
      (fun s hs => by rw [(dw s).deriv]; exact hw s (sub s hs)) z0 tt ht
  have a1 := mono (fun s => D s - u s) (fun s => δ s - u' s) (fun s => (dD s).fun_sub (du s))
    fun s hs => by
      linarith [(abs_le.1 (h s hs)).2]
  have a2 := mono (fun s => D s + u s) (fun s => δ s + u' s) (fun s => (dD s).fun_add (du s))
    fun s hs => by
      linarith [(abs_le.1 (h s hs)).1]
  rw [u0, D0] at a1 a2
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem linear_deriv (r s : ℝ) : HasDerivAt (fun s : ℝ => r * s) r s := by
  have h := (hasDerivAt_id' s).const_mul r
  rw [mul_one] at h
  exact h


/-- Scalar mode difference equation on two distinct backgrounds. -/
theorem scalar_difference (k m a b q r : ℝ) :
    -(k^2+m^2*a^2)*q - (-(k^2+m^2*b^2)*r) =
    -(k^2+m^2*a^2)*(q-r) - m^2*(a^2-b^2)*r := by ring

/-- The energy of the scalar difference cancels the high frequency term. -/
theorem scalar_gap_energy (k V V1 e p forcing : ℝ) :
    2*p*(-(k^2+V)*e+forcing)+V1*e^2+2*(k^2+V)*e*p =
    V1*e^2+2*p*forcing := by ring

/-- Exact derivative identity, without assuming an energy estimate. -/
theorem scalar_gap_derivative (k : ℝ) (V e p : ℝ → ℝ) (t V1 forcing : ℝ)
    (hv : HasDerivAt V V1 t) (he : HasDerivAt e (p t) t)
    (hp : HasDerivAt p (-(k^2+V t)*e t+forcing) t) :
    HasDerivAt (fun s => p s^2+(k^2+V s)*e s^2)
      (V1*e t^2+2*p t*forcing) t := by
  have h := (hp.pow 2).add ((hv.const_add (k^2)).mul (he.pow 2))
  convert h using 1; simp [Pi.pow_apply]; ring

/-- Coercivity of the difference energy for positive squared frequency. -/
theorem scalar_gap_coercive (k V e p : ℝ) (hv : 0 ≤ V) :
    p^2 ≤ p^2+(k^2+V)*e^2 ∧ k^2*e^2 ≤ p^2+(k^2+V)*e^2 := by
  constructor <;> nlinarith [sq_nonneg p, sq_nonneg k, sq_nonneg e,
    mul_nonneg hv (sq_nonneg e), mul_nonneg (sq_nonneg k) (sq_nonneg e)]

/-- The geometric forcing is Lipschitz on bounded scalar backgrounds. -/
theorem scalar_forcing_bound (m a b r A Q D : ℝ)
    (ha : |a| ≤ A) (hb : |b| ≤ A) (hr : |r| ≤ Q) (hd : |a-b| ≤ D) :
    |m^2*(a^2-b^2)*r| ≤ m^2*(2*A*D)*Q := by
  rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg m)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (QBIR38.square_gap a b A D ha hb hd)
    (sq_nonneg m)) hr (abs_nonneg _) (mul_nonneg (sq_nonneg m) (mul_nonneg (mul_nonneg (by norm_num) ((abs_nonneg a).trans ha)) ((abs_nonneg _).trans hd)))

/-- Integrate a genuine scalar energy derivative using the FHT primitive estimate. -/
theorem scalar_energy_memory (E F D b : ℝ → ℝ) (t : ℝ)
    (he : ∀ s, HasDerivAt E (F s) s) (hd : ∀ s, HasDerivAt D (b s) s)
    (h0 : E 0 = 0) (hd0 : D 0 = 0) (ht : 0 ≤ t)
    (hf : ∀ s ∈ Icc 0 t, |F s| ≤ b s) : |E t| ≤ D t :=
  primitive_le he hd h0 hd0 ht hf

end QBIR41

#print axioms QBIR41.primitive_le
#print axioms QBIR41.linear_deriv
#print axioms QBIR41.scalar_difference
#print axioms QBIR41.scalar_gap_energy
#print axioms QBIR41.scalar_gap_derivative
#print axioms QBIR41.scalar_gap_coercive
#print axioms QBIR41.scalar_forcing_bound
#print axioms QBIR41.scalar_energy_memory


namespace QBIR42
open Set

/-- The forcing term can be absorbed into the energy without a frequency loss. -/
theorem forcing_absorption (p f : ℝ) : 2*p*f ≤ p^2+f^2 := by
  nlinarith [sq_nonneg (p-f)]

/-- Uniform differential inequality for the scalar gap, for k² ≥ 1. -/
theorem gap_differential_bound (k V V1 e p f M : ℝ)
    (hk : 1 ≤ k^2) (hv : 0 ≤ V) (hm : |V1| ≤ M) :
    V1*e^2+2*p*f ≤ (M+1)*(p^2+(k^2+V)*e^2)+f^2 := by
  have hM : 0 ≤ M := (abs_nonneg _).trans hm
  have he : e^2 ≤ p^2+(k^2+V)*e^2 := by
    nlinarith [sq_nonneg p, mul_nonneg (sub_nonneg.mpr hk) (sq_nonneg e),
      mul_nonneg hv (sq_nonneg e)]
  have hp := (QBIR41.scalar_gap_coercive k V e p hv).1
  have hV : V1 ≤ M := (le_abs_self _).trans hm
  have h1 := mul_le_mul_of_nonneg_right hV (sq_nonneg e)
  have h2 := mul_le_mul_of_nonneg_left he hM
  linarith [forcing_absorption p f]

/-- Exact integrating-factor derivative for a scalar differential inequality. -/
theorem weighted_derivative (E : ℝ → ℝ) (C t F : ℝ)
    (h : HasDerivAt E F t) :
    HasDerivAt (fun s => Real.exp (-C*s)*E s)
      (Real.exp (-C*t)*(F-C*E t)) t := by
  have he := ((QBIR41.linear_deriv (-C) t).exp).mul h
  convert he using 1; ring

/-- The integrating factor removes the energy term pointwise. -/
theorem weighted_upper (C t E F B : ℝ) (h : F ≤ C*E+B) :
    Real.exp (-C*t)*(F-C*E) ≤ Real.exp (-C*t)*B := by
  exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le

/-- Recover the unweighted estimate from an integrating-factor estimate. -/
theorem recover_energy (C t E B : ℝ)
    (h : Real.exp (-C*t)*E ≤ B) : E ≤ Real.exp (C*t)*B := by
  have h1 := mul_le_mul_of_nonneg_left h (Real.exp_pos (C*t)).le
  rw [← mul_assoc, ← Real.exp_add, show C*t + -C*t = 0 by ring, Real.exp_zero, one_mul] at h1
  exact h1

end QBIR42

#print axioms QBIR42.forcing_absorption
#print axioms QBIR42.gap_differential_bound
#print axioms QBIR42.weighted_derivative
#print axioms QBIR42.weighted_upper
#print axioms QBIR42.recover_energy


namespace QBIR43
open Set

/-- Integrate the weighted energy inequality with a uniform forcing bound. -/
theorem integrated_gap (E F : ℝ → ℝ) (C B t : ℝ)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (ht : 0 ≤ t)
    (hE : ∀ s, HasDerivAt E (F s) s)
    (hF : ∀ s ∈ Icc 0 t, F s ≤ C * E s + B) :
    E t ≤ Real.exp (C*t) * (E 0 + B*t) := by
  let W := fun s : ℝ => B*s - Real.exp (-C*s)*E s
  have dw : ∀ s, HasDerivAt W (B - Real.exp (-C*s)*(F s-C*E s)) s :=
    fun s => (QBIR41.linear_deriv B s).fun_sub (QBIR42.weighted_derivative E C s (F s) (hE s))
  have hm : MonotoneOn W (Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
    · exact fun s _ => (dw s).continuousAt.continuousWithinAt
    · exact fun s _ => (dw s).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [(dw s).deriv]
      have hs' := interior_subset hs
      have h1 := QBIR42.weighted_upper C s (E s) (F s) B (hF s hs')
      have h2 : Real.exp (-C*s) ≤ 1 := by
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hC hs'.1])
      linarith [mul_le_mul_of_nonneg_right h2 hB]
  have h := hm (show (0 : ℝ) ∈ Icc 0 t from ⟨le_rfl, ht⟩)
    (show t ∈ Icc 0 t from ⟨ht, le_rfl⟩) ht
  change B*0 - Real.exp (-C*0)*E 0 ≤ B*t - Real.exp (-C*t)*E t at h
  simp at h
  exact QBIR42.recover_energy C t (E t) (E 0+B*t) (by
    rw [neg_mul]
    linarith)

/-- A common initial mode gives a quadratic energy response to a bounded forcing. -/
theorem zero_initial_gap (E F : ℝ → ℝ) (C L D t : ℝ)
    (hC : 0 ≤ C) (ht : 0 ≤ t) (h0 : E 0 = 0)
    (hE : ∀ s, HasDerivAt E (F s) s)
    (hF : ∀ s ∈ Icc 0 t, F s ≤ C*E s+(L*D)^2) :
    E t ≤ Real.exp (C*t)*((L*D)^2*t) := by
  simpa [h0] using integrated_gap E F C ((L*D)^2) t hC (sq_nonneg _) ht hE hF

/-- Extract the inverse-frequency gain from the energy bound without a square root. -/
theorem frequency_gain (k e p V B : ℝ) (hk : 0 < k^2) (hv : 0 ≤ V)
    (h : p^2+(k^2+V)*e^2 ≤ B) : e^2 ≤ B/k^2 := by
  apply (le_div_iff₀ hk).2
  calc
    e^2*k^2 = k^2*e^2 := mul_comm _ _
    _ ≤ p^2+(k^2+V)*e^2 := (QBIR41.scalar_gap_coercive k V e p hv).2
    _ ≤ B := h

end QBIR43

#print axioms QBIR43.integrated_gap
#print axioms QBIR43.zero_initial_gap
#print axioms QBIR43.frequency_gain


namespace QBIR44

/-- Exact subtraction of two inverse squared frequencies. -/
theorem reciprocal_difference (D H : ℝ) (hd : D ≠ 0) (hh : H ≠ 0) :
    1/D - 1/H = (H-D)/(D*H) := by
  field_simp

/-- The subtraction gains four powers of frequency, not two. -/
theorem reciprocal_gap (k D H A : ℝ) (hk : 0 < k) (hd : k^2 ≤ D)
    (hh : k^2 ≤ H) (ha : |H-D| ≤ A) :
    |1/D-1/H| ≤ A/k^4 := by
  have hp : 0 < k^2 := pow_pos hk _
  have hD := hp.trans_le hd
  have hH := hp.trans_le hh
  have hA := (abs_nonneg _).trans ha
  have hprod : k^4 ≤ D*H := by
    calc
      k^4 = k^2*k^2 := by ring
      _ ≤ D*H := mul_le_mul hd hh hp.le hD.le
  rw [reciprocal_difference D H hD.ne' hH.ne', abs_div,
    abs_of_pos (mul_pos hD hH)]
  exact (div_le_div_of_nonneg_right ha (mul_pos hD hH).le).trans
    (div_le_div_of_nonneg_left hA (pow_pos hk _) hprod)

/-- Separate numerator variation from the cancellation of the denominators. -/
theorem quotient_difference (x y D H : ℝ) (hd : D ≠ 0) (hh : H ≠ 0) :
    x/D-y/H = (x-y)/D+y*(1/D-1/H) := by
  field_simp
  ring

/-- A numerator already of order k⁻² retains fourth-order decay after
subtraction, including the geometry-dependent denominator. -/
theorem subtracted_quotient_bound (k D H x y A B L : ℝ)
    (hk : 1 ≤ k) (hd : k^2 ≤ D) (hh : k^2 ≤ H)
    (ha : |H-D| ≤ A) (hb : |y| ≤ B) (hl : |x-y| ≤ L/k^2) :
    |x/D-y/H| ≤ (L+B*A)/k^4 := by
  have hk0 : 0 < k := zero_lt_one.trans_le hk
  have hp : 0 < k^2 := pow_pos hk0 _
  have hD := hp.trans_le hd
  have hH := hp.trans_le hh
  have hB := (abs_nonneg _).trans hb
  have hL : 0 ≤ L := by
    have h := (abs_nonneg _).trans hl
    by_contra! hn
    exact (not_lt_of_ge h) (div_neg_of_neg_of_pos hn hp)
  rw [quotient_difference x y D H hD.ne' hH.ne', add_div]
  refine (abs_add_le _ _).trans ?_
  apply add_le_add
  · rw [abs_div, abs_of_pos hD]
    calc
      _ ≤ (L/k^2)/D := div_le_div_of_nonneg_right hl hD.le
      _ ≤ (L/k^2)/k^2 := div_le_div_of_nonneg_left (div_nonneg hL hp.le) hp hd
      _ = L/k^4 := by field_simp
  · rw [abs_mul]
    calc
      _ ≤ B*(A/k^4) := mul_le_mul hb (reciprocal_gap k D H A hk0 hd hh ha)
        (abs_nonneg _) hB
      _ = B*A/k^4 := by ring

end QBIR44

#print axioms QBIR44.reciprocal_difference
#print axioms QBIR44.reciprocal_gap
#print axioms QBIR44.quotient_difference
#print axioms QBIR44.subtracted_quotient_bound


namespace QBIR45

/-- Geometry-dependent quotient subtraction with a common Lipschitz factor. -/
theorem relative_quotient (k D H x y A B L d : ℝ)
    (hk : 1 ≤ k) (hd : k^2 ≤ D) (hh : k^2 ≤ H)
    (ha : |H-D| ≤ A*d) (hb : |y| ≤ B)
    (hl : |x-y| ≤ (L*d)/k^2) :
    |x/D-y/H| ≤ (L+B*A)*d/k^4 := by
  calc
    _ ≤ (L*d+B*(A*d))/k^4 :=
      QBIR44.subtracted_quotient_bound k D H x y (A*d) B (L*d) hk hd hh ha hb hl
    _ = _ := by ring

/-- Close the radial UV Lipschitz estimate for a quotient remainder once
its numerator and denominator satisfy the indicated relative bounds. -/
theorem quotient_uv {G : Type*} [MetricSpace G]
    (x D : G → ℝ → ℝ) (C A B L : ℝ)
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hc : ∀ a, Continuous (fun k => x a k / D a k))
    (hr : ∀ a k, 1 ≤ k → |x a k / D a k| ≤ C/k^4)
    (hD : ∀ a k, 1 ≤ k → k^2 ≤ D a k)
    (ha : ∀ a b k, 1 ≤ k → |D b k-D a k| ≤ A*dist a b)
    (hb : ∀ b k, 1 ≤ k → |x b k| ≤ B)
    (hl : ∀ a b k, 1 ≤ k → |x a k-x b k| ≤ L*dist a b/k^2)
    (a b : G) :
    |QBIR38.UV (fun g k => x g k / D g k) a -
      QBIR38.UV (fun g k => x g k / D g k) b| ≤
      ((L+B*A)*QBIR38.mass)*dist a b := by
  apply QBIR38.uv_lipschitz _ C (L+B*A) hC (add_nonneg hL (mul_nonneg hB hA)) hc hr
  intro u v k hk
  exact relative_quotient k (D u k) (D v k) (x u k) (x v k) A B L (dist u v)
    hk (hD u k hk) (hD v k hk) (ha u v k hk) (hb v k hk) (hl u v k hk)

end QBIR45

#print axioms QBIR45.relative_quotient
#print axioms QBIR45.quotient_uv


/- R46: FHT N19A scalar support-sensitive microlocal transfer.
   Original proof bodies retained; matrix-only declarations excluded. -/
namespace QBIR46
open MeasureTheory Filter Set Topology FHTN3Wavefront FHTN2Microlocal
open scoped FourierTransform
local notation "X" => EuclideanSpace ℝ (Fin 8)

def SupportedRegular (U : Set X) (u : TemperedDistribution X ℂ) (x ξ : X) : Prop :=
  ∃ χ : Cutoff X, (∀ᶠ y in 𝓝 x, χ.value y = 1) ∧ Function.support χ.value ⊆ U ∧
    ∃ Γ : Set X, IsOpenCone Γ ∧ ξ ∈ Γ ∧ RapidOn Γ (amplitude u χ)

def SupportedWavefront (U : Set X) (u : TemperedDistribution X ℂ) : Set (X × X) :=
  {p | p.2 ≠ 0 ∧ ¬ SupportedRegular U u p.1 p.2}

def LocalAgreement (U : Set X) (u v : TemperedDistribution X ℂ) : Prop :=
  ∀ f : SchwartzMap X ℂ, Function.support (f : X → ℂ) ⊆ U → u f = v f

theorem local_agreement_refl (U : Set X) (u : TemperedDistribution X ℂ) : LocalAgreement U u u :=
  fun _ _ => rfl

theorem local_agreement_symm {U : Set X} {u v : TemperedDistribution X ℂ}
    (h : LocalAgreement U u v) : LocalAgreement U v u := fun f hf => (h f hf).symm

theorem local_agreement_trans {U : Set X} {u v w : TemperedDistribution X ℂ}
    (h : LocalAgreement U u v) (h' : LocalAgreement U v w) : LocalAgreement U u w :=
  fun f hf => (h f hf).trans (h' f hf)

theorem local_agreement_restrict {U V : Set X} {u v : TemperedDistribution X ℂ}
    (h : LocalAgreement U u v) (hUV : V ⊆ U) : LocalAgreement V u v := fun f hf => h f (hf.trans hUV)

theorem localized_support (χ : Cutoff X) (ξ : X) :
    Function.support (localizedTest χ ξ : X → ℂ) ⊆ Function.support χ.value := by
  intro x hx hzero
  apply hx
  rw [localized_test_apply,hzero,zero_mul]

theorem local_amplitude {U : Set X} {u v : TemperedDistribution X ℂ}
    (h : LocalAgreement U u v) (χ : Cutoff X) (hχ : Function.support χ.value ⊆ U) :
    amplitude u χ = amplitude v χ := by
  funext ξ
  exact h (localizedTest χ ξ) ((localized_support χ ξ).trans hχ)

theorem supported_regular_forget {U : Set X} {u : TemperedDistribution X ℂ} {x ξ : X}
    (h : SupportedRegular U u x ξ) : RegularAt u x ξ := by
  obtain ⟨χ,hχ,_,Γ,hΓ,hξ,hR⟩ := h
  exact ⟨χ,hχ,Γ,hΓ,hξ,hR⟩

theorem supported_regular_mono {U V : Set X} {u : TemperedDistribution X ℂ} {x ξ : X}
    (hUV : U ⊆ V) (h : SupportedRegular U u x ξ) : SupportedRegular V u x ξ := by
  obtain ⟨χ,hχ,hs,Γ,hΓ,hξ,hR⟩ := h
  exact ⟨χ,hχ,hs.trans hUV,Γ,hΓ,hξ,hR⟩

theorem supported_regular_base {U : Set X} {u : TemperedDistribution X ℂ} {x ξ : X}
    (h : SupportedRegular U u x ξ) : x ∈ U := by
  obtain ⟨χ,hχ,hs,_,_,_,_⟩ := h
  apply hs
  change χ.value x ≠ 0
  rw [mem_of_mem_nhds hχ]
  exact one_ne_zero

theorem supported_regular_univ (u : TemperedDistribution X ℂ) (x ξ : X) :
    SupportedRegular Set.univ u x ξ ↔ RegularAt u x ξ := by
  constructor
  · exact supported_regular_forget
  · rintro ⟨χ,hχ,Γ,hΓ,hξ,hR⟩
    exact ⟨χ,hχ,Set.subset_univ _,Γ,hΓ,hξ,hR⟩

theorem supported_regular_local_iff {U : Set X} {u v : TemperedDistribution X ℂ}
    (h : LocalAgreement U u v) (x ξ : X) : SupportedRegular U u x ξ ↔ SupportedRegular U v x ξ := by
  constructor
  · rintro ⟨χ,hχ,hs,Γ,hΓ,hξ,hR⟩
    exact ⟨χ,hχ,hs,Γ,hΓ,hξ,by rwa [← local_amplitude h χ hs]⟩
  · rintro ⟨χ,hχ,hs,Γ,hΓ,hξ,hR⟩
    exact ⟨χ,hχ,hs,Γ,hΓ,hξ,by rwa [local_amplitude h χ hs]⟩

theorem supported_wavefront_local {U : Set X} {u v : TemperedDistribution X ℂ}
    (h : LocalAgreement U u v) : SupportedWavefront U u = SupportedWavefront U v := by
  ext p
  change (p.2 ≠ 0 ∧ ¬ SupportedRegular U u p.1 p.2) ↔ (p.2 ≠ 0 ∧ ¬ SupportedRegular U v p.1 p.2)
  rw [supported_regular_local_iff h]

theorem wavefront_into_supported (U : Set X) (u : TemperedDistribution X ℂ) :
    wavefront u ⊆ SupportedWavefront U u := by
  intro p hp
  exact ⟨hp.1,fun h => hp.2 (supported_regular_forget h)⟩

theorem supported_wavefront_antitone {U V : Set X} (hUV : U ⊆ V) (u : TemperedDistribution X ℂ) :
    SupportedWavefront V u ⊆ SupportedWavefront U u := by
  intro p hp
  exact ⟨hp.1,fun h => hp.2 (supported_regular_mono hUV h)⟩

theorem supported_wavefront_univ (u : TemperedDistribution X ℂ) :
    SupportedWavefront Set.univ u = wavefront u := by
  ext p
  change (p.2 ≠ 0 ∧ ¬ SupportedRegular Set.univ u p.1 p.2) ↔ (p.2 ≠ 0 ∧ ¬ RegularAt u p.1 p.2)
  rw [supported_regular_univ]

theorem supported_regular_smooth_transfer (U : Set X) (u v : TemperedDistribution X ℂ) (K : X → ℂ)
    (hK : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) K) (h : SmoothDifference u v K) (x ξ : X) :
    SupportedRegular U u x ξ ↔ SupportedRegular U v x ξ := by
  constructor
  · rintro ⟨χ,hχ,hs,Γ,hΓ,hξ,hR⟩
    exact ⟨χ,hχ,hs,Γ,hΓ,hξ,(localized_transfer K χ.value (amplitude u χ) (amplitude v χ) hK χ.smooth χ.compact
      (localized_difference u v K h χ) Γ).mp hR⟩
  · rintro ⟨χ,hχ,hs,Γ,hΓ,hξ,hR⟩
    exact ⟨χ,hχ,hs,Γ,hΓ,hξ,(localized_transfer K χ.value (amplitude u χ) (amplitude v χ) hK χ.smooth χ.compact
      (localized_difference u v K h χ) Γ).mpr hR⟩

theorem supported_wavefront_smooth_transfer (U : Set X) (u v : TemperedDistribution X ℂ) (K : X → ℂ)
    (hK : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) K) (h : SmoothDifference u v K) :
    SupportedWavefront U u = SupportedWavefront U v := by
  ext p
  change (p.2 ≠ 0 ∧ ¬ SupportedRegular U u p.1 p.2) ↔ (p.2 ≠ 0 ∧ ¬ SupportedRegular U v p.1 p.2)
  rw [supported_regular_smooth_transfer U u v K hK h]


end QBIR46

#print axioms QBIR46.local_agreement_refl
#print axioms QBIR46.local_agreement_symm
#print axioms QBIR46.local_agreement_trans
#print axioms QBIR46.local_agreement_restrict
#print axioms QBIR46.localized_support
#print axioms QBIR46.local_amplitude
#print axioms QBIR46.supported_regular_forget
#print axioms QBIR46.supported_regular_mono
#print axioms QBIR46.supported_regular_base
#print axioms QBIR46.supported_regular_univ
#print axioms QBIR46.supported_regular_local_iff
#print axioms QBIR46.supported_wavefront_local
#print axioms QBIR46.wavefront_into_supported
#print axioms QBIR46.supported_wavefront_antitone
#print axioms QBIR46.supported_wavefront_univ
#print axioms QBIR46.supported_regular_smooth_transfer
#print axioms QBIR46.supported_wavefront_smooth_transfer


/- R47: direct FHT N4 and EBP B/C transfers. EBP source blob 1b62b87ba6ec61a354f257e44816c00d64a61de6. -/
namespace QBIR47FHT
open MeasureTheory Filter Set Topology FHTN3Wavefront FHTN2Microlocal
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem wavefront_scale (u : TemperedDistribution X ℂ) (x ξ : X) (r : ℝ) (hr : 0 < r) :
    (x,ξ) ∈ wavefront u ↔ (x,r • ξ) ∈ wavefront u := by
  change (ξ ≠ 0 ∧ ¬ RegularAt u x ξ) ↔ (r • ξ ≠ 0 ∧ ¬ RegularAt u x (r • ξ))
  rw [← regularAt_positive_scale u x ξ r hr]
  simp [ne_of_gt hr]

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem amplitude_add (u v : TemperedDistribution X ℂ) (χ : Cutoff X) (ξ : X) :
    amplitude (u+v) χ ξ = amplitude u χ ξ + amplitude v χ ξ := rfl

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem amplitude_sub (u v : TemperedDistribution X ℂ) (χ : Cutoff X) (ξ : X) :
    amplitude (u-v) χ ξ = amplitude u χ ξ - amplitude v χ ξ := rfl

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem amplitude_smul (c : ℂ) (u : TemperedDistribution X ℂ) (χ : Cutoff X) (ξ : X) :
    amplitude (c • u) χ ξ = c * amplitude u χ ξ := rfl

omit [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem rapid_smul (c : ℂ) (Γ : Set X) (f : X → ℂ) (h : RapidOn Γ f) :
    RapidOn Γ (fun ξ => c * f ξ) := by
  intro n
  obtain ⟨C,hC⟩ := h n
  refine ⟨‖c‖*C,?_⟩
  intro ξ hξ
  rw [norm_mul]
  calc
    ‖ξ‖ ^ n * (‖c‖ * ‖f ξ‖) = ‖c‖ * (‖ξ‖ ^ n * ‖f ξ‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hC ξ hξ) (norm_nonneg _)

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem regularAt_smul (c : ℂ) (u : TemperedDistribution X ℂ) (x ξ : X) (h : RegularAt u x ξ) :
    RegularAt (c • u) x ξ := by
  obtain ⟨χ,hχ,Γ,hΓ,hξ,hR⟩ := h
  refine ⟨χ,hχ,Γ,hΓ,hξ,?_⟩
  have he : amplitude (c • u) χ = fun η => c * amplitude u χ η := by
    funext η
    exact amplitude_smul c u χ η
  rw [he]
  exact rapid_smul c Γ (amplitude u χ) hR

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem wavefront_smul_subset (c : ℂ) (u : TemperedDistribution X ℂ) : wavefront (c • u) ⊆ wavefront u := by
  intro p hp
  exact ⟨hp.1,fun h => hp.2 (regularAt_smul c u p.1 p.2 h)⟩

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem wavefront_smul_nonzero (c : ℂ) (hc : c ≠ 0) (u : TemperedDistribution X ℂ) :
    wavefront (c • u) = wavefront u := by
  apply Set.Subset.antisymm (wavefront_smul_subset c u)
  have h := wavefront_smul_subset c⁻¹ (c • u)
  simpa only [smul_smul,inv_mul_cancel₀ hc,one_smul] using h
end QBIR47FHT

namespace QBIR47EBP
theorem b_trace_determines_pressure (r p A : ℝ) (h : -r+3*p=A) :
    p = (A+r)/3 := by linarith

theorem b_conservation_trace_equiv (a r p A dr : ℝ) (h : -r+3*p=A) :
    a*dr+3*(r+p)=0 ↔ a*dr+4*r+A=0 := by
  constructor
  · intro hh
    linarith
  · intro hh
    linarith

theorem b_weighted_difference_derivative (r s : ℝ → ℝ) (a dr ds A : ℝ)
    (hr : HasDerivAt r dr a) (hs : HasDerivAt s ds a)
    (h₁ : a*dr+4*r a+A=0) (h₂ : a*ds+4*s a+A=0) :
    HasDerivAt (fun x => x^4*(r x-s x)) 0 a := by
  have h := ((hasDerivAt_id a).pow 4).mul (hr.sub hs)
  have he : (4:ℝ)*a^3*(r a-s a)+a^4*(dr-ds)=0 := by
    linear_combination a^3*(h₁-h₂)
  convert h using 1
  all_goals first | rfl | (simp; nlinarith [he])

theorem c_weighted_difference_constant (r s : ℝ → ℝ) (U : Set ℝ)
    (ho : IsOpen U) (hc : IsPreconnected U) (dr ds A : ℝ → ℝ)
    (hr : ∀ x ∈ U, HasDerivAt r (dr x) x)
    (hs : ∀ x ∈ U, HasDerivAt s (ds x) x)
    (h₁ : ∀ x ∈ U, x*dr x+4*r x+A x=0)
    (h₂ : ∀ x ∈ U, x*ds x+4*s x+A x=0)
    (x y : ℝ) (hx : x ∈ U) (hy : y ∈ U) :
    x^4*(r x-s x)=y^4*(r y-s y) := by
  have h (z : ℝ) (hz : z ∈ U) : HasDerivAt (fun t => t^4*(r t-s t)) 0 z :=
    b_weighted_difference_derivative r s z (dr z) (ds z) (A z)
      (hr z hz) (hs z hz) (h₁ z hz) (h₂ z hz)
  exact ho.is_const_of_deriv_eq_zero hc
    (fun z hz => (h z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (h z hz).deriv) hx hy

theorem density_unique (r s : ℝ → ℝ) (U : Set ℝ)
    (ho : IsOpen U) (hc : IsPreconnected U) (dr ds A : ℝ → ℝ)
    (hr : ∀ x ∈ U, HasDerivAt r (dr x) x)
    (hs : ∀ x ∈ U, HasDerivAt s (ds x) x)
    (h₁ : ∀ x ∈ U, x*dr x+4*r x+A x=0)
    (h₂ : ∀ x ∈ U, x*ds x+4*s x+A x=0)
    (hn : ∀ x ∈ U, x ≠ 0) (x₀ : ℝ) (hx₀ : x₀ ∈ U)
    (hinit : r x₀ = s x₀) : ∀ x ∈ U, r x = s x := by
  intro x hx
  have h := c_weighted_difference_constant r s U ho hc dr ds A hr hs h₁ h₂ x x₀ hx hx₀
  rw [hinit, sub_self, mul_zero] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (pow_ne_zero 4 (hn x hx)))

end QBIR47EBP

#print axioms QBIR47FHT.wavefront_scale
#print axioms QBIR47FHT.amplitude_add
#print axioms QBIR47FHT.amplitude_sub
#print axioms QBIR47FHT.amplitude_smul
#print axioms QBIR47FHT.rapid_smul
#print axioms QBIR47FHT.regularAt_smul
#print axioms QBIR47FHT.wavefront_smul_subset
#print axioms QBIR47FHT.wavefront_smul_nonzero
#print axioms QBIR47EBP.b_trace_determines_pressure
#print axioms QBIR47EBP.b_conservation_trace_equiv
#print axioms QBIR47EBP.b_weighted_difference_derivative
#print axioms QBIR47EBP.c_weighted_difference_constant
#print axioms QBIR47EBP.density_unique


/- R48: FHT paired estimates, primitive calculus, clipping and Volterra path control. Original source ranges 123019–123374, 123541–123543, 130481–130760 (selected blocks). -/
namespace QBIR48
open Set MeasureTheory Filter Topology
open scoped Interval
open QBIR41 (primitive_le linear_deriv)
def Pr (K d x y : ℝ) : Prop := |x| ≤ K ∧ |y| ≤ K ∧ |x - y| ≤ K * d

theorem pr_nonneg {K d x y : ℝ} (h : Pr K d x y) : 0 ≤ K := (abs_nonneg x).trans h.1

theorem pr_mono {K L d x y : ℝ} (hd : 0 ≤ d) (hKL : K ≤ L) (h : Pr K d x y) : Pr L d x y :=
  ⟨h.1.trans hKL, h.2.1.trans hKL, h.2.2.trans (mul_le_mul_of_nonneg_right hKL hd)⟩

theorem pr_const {d : ℝ} (hd : 0 ≤ d) (x : ℝ) : Pr |x| d x x := by
  refine ⟨le_refl _, le_refl _, ?_⟩
  rw [sub_self, abs_zero]
  exact mul_nonneg (abs_nonneg x) hd

theorem pr_add {K L d x y u v : ℝ} (h : Pr K d x y) (g : Pr L d u v) :
    Pr (K + L) d (x + u) (y + v) := by
  refine ⟨(abs_add_le _ _).trans (add_le_add h.1 g.1),
    (abs_add_le _ _).trans (add_le_add h.2.1 g.2.1), ?_⟩
  have e : x + u - (y + v) = (x - y) + (u - v) := by ring
  rw [e, add_mul]
  exact (abs_add_le _ _).trans (add_le_add h.2.2 g.2.2)

theorem pr_neg {K d x y : ℝ} (h : Pr K d x y) : Pr K d (-x) (-y) := by
  refine ⟨by rw [abs_neg]; exact h.1, by rw [abs_neg]; exact h.2.1, ?_⟩
  have e : -x - -y = -(x - y) := by ring
  rw [e, abs_neg]
  exact h.2.2

theorem pr_sub {K L d x y u v : ℝ} (h : Pr K d x y) (g : Pr L d u v) :
    Pr (K + L) d (x - u) (y - v) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact pr_add h (pr_neg g)

theorem pr_mul {K L d x y u v : ℝ} (hd : 0 ≤ d) (h : Pr K d x y) (g : Pr L d u v) :
    Pr (2 * (K * L)) d (x * u) (y * v) := by
  have hK := pr_nonneg h
  have hL := pr_nonneg g
  have hKL := mul_nonneg hK hL
  have b1 : |x * u| ≤ K * L := by
    rw [abs_mul]
    exact mul_le_mul h.1 g.1 (abs_nonneg _) hK
  have b2 : |y * v| ≤ K * L := by
    rw [abs_mul]
    exact mul_le_mul h.2.1 g.2.1 (abs_nonneg _) hK
  refine ⟨b1.trans (by linarith), b2.trans (by linarith), ?_⟩
  have e : x * u - y * v = x * (u - v) + (x - y) * v := by ring
  have c1 : |x * (u - v)| ≤ K * (L * d) := by
    rw [abs_mul]
    exact mul_le_mul h.1 g.2.2 (abs_nonneg _) hK
  have c2 : |(x - y) * v| ≤ K * d * L := by
    rw [abs_mul]
    exact mul_le_mul h.2.2 g.2.1 (abs_nonneg _) (mul_nonneg hK hd)
  rw [e]
  refine (abs_add_le _ _).trans ?_
  linarith

/-- A common factor of size at most τ. -/
theorem pr_scale {K d x y s τ : ℝ} (h : Pr K d x y) (hs : |s| ≤ τ) :
    Pr (τ * K) d (s * x) (s * y) := by
  have hK := pr_nonneg h
  have hτ : 0 ≤ τ := (abs_nonneg s).trans hs
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_mul]
    exact mul_le_mul hs h.1 (abs_nonneg _) hτ
  · rw [abs_mul]
    exact mul_le_mul hs h.2.1 (abs_nonneg _) hτ
  · rw [← mul_sub, abs_mul, mul_assoc]
    exact mul_le_mul hs h.2.2 (abs_nonneg _) hτ

theorem pr_inv {K b d x y : ℝ} (hd : 0 ≤ d) (hb : 0 < b) (hx : b ≤ x) (hy : b ≤ y)
    (h : Pr K d x y) : Pr (b⁻¹ + b⁻¹ * b⁻¹ * K) d x⁻¹ y⁻¹ := by
  have hK := pr_nonneg h
  have x0 : 0 < x := hb.trans_le hx
  have y0 : 0 < y := hb.trans_le hy
  have bi : 0 < b⁻¹ := inv_pos.2 hb
  have ix : x⁻¹ ≤ b⁻¹ := inv_anti₀ hb hx
  have iy : y⁻¹ ≤ b⁻¹ := inv_anti₀ hb hy
  have ax : |x⁻¹| ≤ b⁻¹ := by
    rw [abs_of_pos (inv_pos.2 x0)]
    exact ix
  have ay : |y⁻¹| ≤ b⁻¹ := by
    rw [abs_of_pos (inv_pos.2 y0)]
    exact iy
  have p0 : 0 ≤ b⁻¹ * b⁻¹ * K := mul_nonneg (mul_pos bi bi).le hK
  refine ⟨ax.trans (by linarith), ay.trans (by linarith), ?_⟩
  have e : x⁻¹ - y⁻¹ = -(x⁻¹ * y⁻¹ * (x - y)) := by
    have e1 : x * x⁻¹ = 1 := mul_inv_cancel₀ x0.ne'
    have e2 : y * y⁻¹ = 1 := mul_inv_cancel₀ y0.ne'
    linear_combination y⁻¹ * e1 - x⁻¹ * e2
  rw [e, abs_neg, abs_mul, abs_mul]
  have m1 := mul_le_mul ax ay (abs_nonneg _) bi.le
  have m2 := mul_le_mul m1 h.2.2 (abs_nonneg _) (mul_pos bi bi).le
  have m3 := mul_nonneg bi.le hd
  linarith

theorem log_diff {b x y : ℝ} (hb : 0 < b) (hx : b ≤ x) (hy : b ≤ y) :
    Real.log x - Real.log y ≤ b⁻¹ * |x - y| := by
  have x0 : 0 < x := hb.trans_le hx
  have y0 : 0 < y := hb.trans_le hy
  rw [← Real.log_div x0.ne' y0.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos x0 y0)).trans ?_
  have e : x / y - 1 = y⁻¹ * (x - y) := by
    have e2 : y * y⁻¹ = 1 := mul_inv_cancel₀ y0.ne'
    rw [div_eq_mul_inv]
    linear_combination e2
  rw [e]
  have m1 := mul_le_mul_of_nonneg_left (le_abs_self (x - y)) (inv_pos.2 y0).le
  have m2 := mul_le_mul_of_nonneg_right (inv_anti₀ hb hy) (abs_nonneg (x - y))
  exact m1.trans m2

theorem log_size {K b x : ℝ} (hb : 0 < b) (hx : b ≤ x) (hK : |x| ≤ K) :
    |Real.log x| ≤ K + b⁻¹ := by
  have x0 : 0 < x := hb.trans_le hx
  have bi : 0 < b⁻¹ := inv_pos.2 hb
  have h1 := Real.log_le_sub_one_of_pos x0
  have h2 := Real.log_le_sub_one_of_pos (inv_pos.2 x0)
  rw [Real.log_inv] at h2
  have h3 := inv_anti₀ hb hx
  have h4 := le_abs_self x
  rw [abs_le]
  constructor
  · linarith [abs_nonneg x]
  · linarith

theorem pr_log {K b d x y : ℝ} (hd : 0 ≤ d) (hb : 0 < b) (hx : b ≤ x) (hy : b ≤ y)
    (h : Pr K d x y) : Pr (K + b⁻¹ + b⁻¹ * K) d (Real.log x) (Real.log y) := by
  have hK := pr_nonneg h
  have bi : 0 < b⁻¹ := inv_pos.2 hb
  have p0 := mul_nonneg bi.le hK
  refine ⟨(log_size hb hx h.1).trans (by linarith), (log_size hb hy h.2.1).trans (by linarith), ?_⟩
  have m := mul_le_mul_of_nonneg_left h.2.2 bi.le
  have p1 := mul_nonneg (add_nonneg hK bi.le) hd
  have l1 := log_diff hb hx hy
  have l2 := log_diff hb hy hx
  rw [abs_sub_comm] at l2
  have e : (K + b⁻¹ + b⁻¹ * K) * d = (K + b⁻¹) * d + b⁻¹ * (K * d) := by ring
  rw [e, abs_le]
  constructor
  · linarith
  · linarith


noncomputable def pri (g : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, g s

theorem pri_zero (g : ℝ → ℝ) : pri g 0 = 0 := intervalIntegral.integral_same

theorem d_pri {g : ℝ → ℝ} (hg : Continuous g) (t : ℝ) : HasDerivAt (pri g) (g t) t :=
  (hg.integral_hasStrictDerivAt 0 t).hasDerivAt

theorem pri_cont {g : ℝ → ℝ} (hg : Continuous g) : Continuous (pri g) :=
  continuous_iff_continuousAt.2 fun t => (d_pri hg t).continuousAt

theorem pri_sub {g f : ℝ → ℝ} (hg : Continuous g) (hf : Continuous f) (t : ℝ) :
    pri (fun s => g s - f s) t = pri g t - pri f t :=
  intervalIntegral.integral_sub (hg.intervalIntegrable 0 t) (hf.intervalIntegrable 0 t)


noncomputable def acc (g : ℝ → ℝ) (t : ℝ) : ℝ := pri g t
noncomputable def vel (c : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ := c + pri (pri g) t
noncomputable def scl (c : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ := c * t + pri (pri (pri g)) t

/-! ### Cutting off large values -/

noncomputable def trim (R x : ℝ) : ℝ := max (-R) (min R x)

theorem trim_abs {R : ℝ} (hR : 0 ≤ R) (x : ℝ) : |trim R x| ≤ R :=
  abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem trim_lip (R x y : ℝ) : |trim R x - trim R y| ≤ |x - y| := by
  unfold trim
  have h1 := abs_max_sub_max_le_abs (min R x) (min R y) (-R)
  rw [max_comm (min R x), max_comm (min R y)] at h1
  have h2 := abs_min_sub_min_le_max R x R y
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg (x - y))] at h2
  exact h1.trans h2

theorem trim_eq {R x : ℝ} (h : |x| ≤ R) : trim R x = x := by
  have h1 := abs_le.1 h
  unfold trim
  rw [min_eq_right h1.2, max_eq_right h1.1]

theorem trim_continuous (R : ℝ) : Continuous (trim R) := by
  unfold trim
  exact continuous_const.max (continuous_const.min continuous_id)

/-- If the value after the cut is smaller than R, then nothing was cut. -/
theorem trim_inactive {R x : ℝ} (h : |trim R x| < R) : trim R x = x := by
  have h1 := abs_lt.1 h
  unfold trim at h1 ⊢
  have h2 : min R x < R := lt_of_le_of_lt (le_max_right _ _) h1.2
  have h3 : x < R := by
    rcases min_lt_iff.1 h2 with h | h
    · exact absurd h (lt_irrefl _)
    · exact h
  rw [min_eq_right h3.le] at h1 ⊢
  have h4 : -R < x := by
    rcases lt_max_iff.1 h1.1 with h | h
    · exact absurd h (lt_irrefl _)
    · exact h
  exact max_eq_right h4.le


/-- Bound for all data of a path on [0, T]. -/
noncomputable def pathK (c R T : ℝ) : ℝ := c * (1 + T) + (R + 1) * (1 + T) ^ 3

theorem pathK_facts {c R T : ℝ} (hc : 0 ≤ c) (hR : 0 ≤ R) (hT : 0 ≤ T) :
    1 ≤ pathK c R T ∧ T ≤ pathK c R T ∧ T ^ 2 ≤ pathK c R T ∧ R ≤ pathK c R T ∧
      R * T ≤ pathK c R T ∧ c + R * T ^ 2 ≤ pathK c R T ∧
      c * T + R * T ^ 3 ≤ pathK c R T := by
  have t2 := pow_nonneg hT 2
  have t3 := pow_nonneg hT 3
  have r1 := mul_nonneg hR hT
  have r2 := mul_nonneg hR t2
  have r3 := mul_nonneg hR t3
  have c1 := mul_nonneg hc hT
  have e : pathK c R T = c + c * T + (R + 3 * (R * T) + 3 * (R * T ^ 2) + R * T ^ 3 + 1 + 3 * T +
      3 * T ^ 2 + T ^ 3) := by
    unfold pathK
    ring
  rw [e]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- Two paths with bounded third derivatives. All data differ by at most the integral of the
difference of the third derivatives. -/
theorem path_volterra {g f D δ : ℝ → ℝ} {c R T t : ℝ} (hc : 0 ≤ c) (hR : 0 ≤ R) (cg : Continuous g)
    (cf : Continuous f) (bg : ∀ s, 0 ≤ s → |g s| ≤ R) (bf : ∀ s, 0 ≤ s → |f s| ≤ R)
    (D0 : D 0 = 0) (dD : ∀ s, HasDerivAt D (δ s) s) (δ0 : ∀ s, 0 ≤ s → 0 ≤ δ s)
    (ht : t ∈ Icc 0 T) (h : ∀ s ∈ Icc 0 t, |g s - f s| ≤ δ s) :
    0 ≤ D t ∧ ∀ s ∈ Icc 0 t, Pr (pathK c R T) (D t) (scl c g s) (scl c f s) ∧
      Pr (pathK c R T) (D t) (vel c g s) (vel c f s) ∧
      Pr (pathK c R T) (D t) (acc g s) (acc f s) := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  obtain ⟨k1, k2, k3, -, k5, k6, k7⟩ := pathK_facts hc hR hT
  have grow : ∀ s ∈ Icc 0 t, D s ≤ D t := by
    intro s hs
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      (fun r _ => (dD r).continuousAt.continuousWithinAt)
      (fun r _ => (dD r).differentiableAt.differentiableWithinAt) (fun r hr => ?_) hs
      ⟨ht.1, le_refl _⟩ hs.2
    rw [(dD r).deriv]
    exact δ0 r (interior_subset hr).1
  have Dt : 0 ≤ D t := by
    have p := grow 0 ⟨le_refl _, ht.1⟩
    rw [D0] at p
    exact p
  -- one path
  have size : ∀ u : ℝ → ℝ, Continuous u → (∀ s, 0 ≤ s → |u s| ≤ R) → ∀ s ∈ Icc 0 t,
      |pri u s| ≤ R * T ∧ |pri (pri u) s| ≤ R * T ^ 2 ∧ |pri (pri (pri u)) s| ≤ R * T ^ 3 := by
    intro u cu bu
    have sT : ∀ s ∈ Icc 0 t, s ≤ T := fun s hs => hs.2.trans ht.2
    have a1 : ∀ s ∈ Icc 0 t, |pri u s| ≤ R * T := fun s hs =>
      (primitive_le (d_pri cu) (linear_deriv R) (pri_zero u) (mul_zero R) hs.1
        fun r hr => bu r hr.1).trans (mul_le_mul_of_nonneg_left (sT s hs) hR)
    have a2 : ∀ s ∈ Icc 0 t, |pri (pri u) s| ≤ R * T ^ 2 := by
      intro s hs
      have p := primitive_le (d_pri (pri_cont cu)) (linear_deriv (R * T)) (pri_zero (pri u))
        (mul_zero (R * T)) hs.1 fun r hr => a1 r ⟨hr.1, hr.2.trans hs.2⟩
      have m := mul_le_mul_of_nonneg_left (sT s hs) (mul_nonneg hR hT)
      have e : R * T * T = R * T ^ 2 := by ring
      rw [e] at m
      exact p.trans m
    refine fun s hs => ⟨a1 s hs, a2 s hs, ?_⟩
    have p := primitive_le (d_pri (pri_cont (pri_cont cu))) (linear_deriv (R * T ^ 2))
      (pri_zero (pri (pri u))) (mul_zero (R * T ^ 2)) hs.1
      fun r hr => a2 r ⟨hr.1, hr.2.trans hs.2⟩
    have m := mul_le_mul_of_nonneg_left (sT s hs) (mul_nonneg hR (pow_nonneg hT 2))
    have e : R * T ^ 2 * T = R * T ^ 3 := by ring
    rw [e] at m
    exact p.trans m
  -- the difference
  have d1 : ∀ s ∈ Icc 0 t, |pri g s - pri f s| ≤ D t := fun s hs =>
    (primitive_le (u := fun s => pri g s - pri f s) (u' := fun s => g s - f s)
      (fun r => (d_pri cg r).fun_sub (d_pri cf r)) dD
      (by rw [pri_zero, pri_zero, sub_self]) D0 hs.1
      fun r hr => h r ⟨hr.1, hr.2.trans hs.2⟩).trans (grow s hs)
  have d2 : ∀ s ∈ Icc 0 t, |pri (pri g) s - pri (pri f) s| ≤ D t * T := fun s hs =>
    (primitive_le (u := fun s => pri (pri g) s - pri (pri f) s) (u' := fun s => pri g s - pri f s)
      (fun r => (d_pri (pri_cont cg) r).fun_sub (d_pri (pri_cont cf) r)) (linear_deriv (D t))
      (by rw [pri_zero, pri_zero, sub_self])
      (mul_zero (D t)) hs.1 fun r hr => d1 r ⟨hr.1, hr.2.trans hs.2⟩).trans
      (mul_le_mul_of_nonneg_left (hs.2.trans ht.2) Dt)
  have d3 : ∀ s ∈ Icc 0 t, |pri (pri (pri g)) s - pri (pri (pri f)) s| ≤ D t * T * T := fun s hs =>
    (primitive_le (u := fun s => pri (pri (pri g)) s - pri (pri (pri f)) s)
      (u' := fun s => pri (pri g) s - pri (pri f) s)
      (fun r => (d_pri (pri_cont (pri_cont cg)) r).fun_sub (d_pri (pri_cont (pri_cont cf)) r))
      (linear_deriv (D t * T))
      (by rw [pri_zero, pri_zero, sub_self])
      (mul_zero (D t * T)) hs.1 fun r hr => d2 r ⟨hr.1, hr.2.trans hs.2⟩).trans
      (mul_le_mul_of_nonneg_left (hs.2.trans ht.2) (mul_nonneg Dt hT))
  refine ⟨Dt, fun s hs => ?_⟩
  obtain ⟨g1, g2, g3⟩ := size g cg bg s hs
  obtain ⟨f1, f2, f3⟩ := size f cf bf s hs
  have m1 := mul_le_mul_of_nonneg_right k1 Dt
  have m2 := mul_le_mul_of_nonneg_right k2 Dt
  have m3 := mul_le_mul_of_nonneg_right k3 Dt
  have cs : |c * s| ≤ c * T := by
    rw [abs_of_nonneg (mul_nonneg hc hs.1)]
    exact mul_le_mul_of_nonneg_left (hs.2.trans ht.2) hc
  have cc : |c| = c := abs_of_nonneg hc
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · change |c * s + pri (pri (pri g)) s| ≤ _
    exact (abs_add_le _ _).trans (by linarith)
  · change |c * s + pri (pri (pri f)) s| ≤ _
    exact (abs_add_le _ _).trans (by linarith)
  · have e : scl c g s - scl c f s = pri (pri (pri g)) s - pri (pri (pri f)) s := by
      unfold scl
      ring
    have e2 : D t * T * T = T ^ 2 * D t := by ring
    rw [e]
    linarith [d3 s hs]
  · change |c + pri (pri g) s| ≤ _
    exact (abs_add_le _ _).trans (by linarith)
  · change |c + pri (pri f) s| ≤ _
    exact (abs_add_le _ _).trans (by linarith)
  · have e : vel c g s - vel c f s = pri (pri g) s - pri (pri f) s := by
      unfold vel
      ring
    rw [e]
    linarith [d2 s hs]
  · exact g1.trans k5
  · exact f1.trans k5
  · have p := d1 s hs
    rw [one_mul] at m1
    exact p.trans m1


theorem same_path {g f : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (h : ∀ s, s ≤ T → g s = f s) (c : ℝ) {t : ℝ}
    (ht : t ≤ T) : scl c g t = scl c f t ∧ vel c g t = vel c f t ∧ acc g t = acc f t := by
  have one : ∀ u w : ℝ → ℝ, (∀ s, s ≤ T → u s = w s) → ∀ s, s ≤ T → pri u s = pri w s := by
    intro u w e s hs
    unfold pri
    refine intervalIntegral.integral_congr fun r hr => ?_
    exact e r (hr.2.trans (max_le hT hs))
  have p1 := one g f h
  have p2 := one _ _ p1
  have p3 := one _ _ p2
  refine ⟨?_, ?_, p1 t ht⟩
  · unfold scl
    rw [p3 t ht]
  · unfold vel
    rw [p2 t ht]

theorem cont_Ici {f : ℝ → ℝ} (h : ∀ T, 0 ≤ T → ContinuousOn f (Icc 0 T)) :
    ContinuousOn f (Ici 0) := by
  intro t ht
  have ht0 : 0 ≤ t := ht
  have h1 := h (t + 1) (by linarith) t ⟨ht0, by linarith⟩
  refine h1.mono_of_mem_nhdsWithin ?_
  rw [← Ici_inter_Iic]
  exact inter_mem_nhdsWithin (Ici 0) (Iic_mem_nhds (by linarith))

/-! ### All modes -/

theorem shifted_path_gap {g f D δ : ℝ → ℝ} {c R T t a₀ : ℝ}
    (hc : 0 ≤ c) (hR : 0 ≤ R) (cg : Continuous g) (cf : Continuous f)
    (bg : ∀ s, 0 ≤ s → |g s| ≤ R) (bf : ∀ s, 0 ≤ s → |f s| ≤ R)
    (D0 : D 0 = 0) (dD : ∀ s, HasDerivAt D (δ s) s)
    (δ0 : ∀ s, 0 ≤ s → 0 ≤ δ s) (ht : t ∈ Icc 0 T)
    (h : ∀ s ∈ Icc 0 t, |g s - f s| ≤ δ s) :
    ∀ s ∈ Icc 0 t, |(a₀ + scl c g s) - (a₀ + scl c f s)| ≤ pathK c R T * D t := by
  intro s hs
  have hp := (path_volterra hc hR cg cf bg bf D0 dD δ0 ht h).2 s hs
  rw [show a₀ + scl c g s - (a₀ + scl c f s) = scl c g s - scl c f s by ring]
  exact hp.1.2.2

end QBIR48

#print axioms QBIR48.pr_nonneg
#print axioms QBIR48.pr_mono
#print axioms QBIR48.pr_const
#print axioms QBIR48.pr_add
#print axioms QBIR48.pr_neg
#print axioms QBIR48.pr_sub
#print axioms QBIR48.pr_mul
#print axioms QBIR48.pr_scale
#print axioms QBIR48.pr_inv
#print axioms QBIR48.log_diff
#print axioms QBIR48.log_size
#print axioms QBIR48.pr_log
#print axioms QBIR48.pri_zero
#print axioms QBIR48.d_pri
#print axioms QBIR48.pri_cont
#print axioms QBIR48.pri_sub
#print axioms QBIR48.trim_abs
#print axioms QBIR48.trim_lip
#print axioms QBIR48.trim_eq
#print axioms QBIR48.trim_continuous
#print axioms QBIR48.trim_inactive
#print axioms QBIR48.pathK_facts
#print axioms QBIR48.path_volterra
#print axioms QBIR48.same_path
#print axioms QBIR48.cont_Ici
#print axioms QBIR48.shifted_path_gap

/- R49: FHT N38 geometric counterterms, original proofs, with existing conservation algebra reused. -/
namespace QBIR49FHT
abbrev Smooth (f : ℝ → ℝ) := ContDiff ℝ ((⊤ : ENat) : WithTop ENat) f
theorem smooth_deriv {f : ℝ → ℝ} (h : Smooth f) : Smooth (deriv f) :=
  (contDiff_infty_iff_deriv.mp h).2
open Set Filter Topology MeasureTheory
open scoped Topology BigOperators
set_option maxHeartbeats 12000000

open FHTN38Geometry

def qarA22Curvature (H : ℝ→ℝ) (t : ℝ) : ℝ := 6*(deriv H t+2*(H t)^2)

def qarA22EinsteinRho (H : ℝ→ℝ) (t : ℝ) : ℝ := 3*(H t)^2
def qarA22EinsteinP (H : ℝ→ℝ) (t : ℝ) : ℝ := -(2*deriv H t+3*(H t)^2)

def qarA22R2Rho (H : ℝ→ℝ) (t : ℝ) : ℝ :=
  -6*qarA22Curvature H t*(deriv H t+(H t)^2)+(qarA22Curvature H t)^2/2+6*H t*deriv (qarA22Curvature H) t

def qarA22R2P (H : ℝ→ℝ) (t : ℝ) : ℝ :=
  2*qarA22Curvature H t*(deriv H t+3*(H t)^2)-(qarA22Curvature H t)^2/2-
    2*deriv (deriv (qarA22Curvature H)) t-4*H t*deriv (qarA22Curvature H) t

theorem qar_a22_curvature_smooth (H : ℝ→ℝ) (hH : Smooth H) : Smooth (qarA22Curvature H) :=
  contDiff_const.mul ((smooth_deriv hH).add (contDiff_const.mul (hH.pow 2)))

theorem qar_a22_curvature_derivative (H : ℝ→ℝ) (hH : Smooth H) (t : ℝ) :
    HasDerivAt (qarA22Curvature H) (6*(deriv (deriv H) t+4*H t*deriv H t)) t := by
  have h := (hH.differentiable (by simp) t).hasDerivAt
  have h' := ((smooth_deriv hH).differentiable (by simp) t).hasDerivAt
  apply ((h'.add ((h.pow 2).const_mul 2)).const_mul 6).congr_deriv
  ring

theorem qar_a22_einstein_conserved (H : ℝ→ℝ) (hH : Smooth H) :
    qarA22Conserved H (qarA22EinsteinRho H) (qarA22EinsteinP H) := by
  intro t
  have h := (hH.differentiable (by simp) t).hasDerivAt
  apply ((h.pow 2).const_mul 3).congr_deriv
  unfold qarA22EinsteinRho qarA22EinsteinP
  ring

theorem qar_a22_R2_density_derivative (H : ℝ→ℝ) (hH : Smooth H) (t : ℝ) :
    HasDerivAt (qarA22R2Rho H)
      (-6*(deriv (qarA22Curvature H) t*(deriv H t+(H t)^2)+qarA22Curvature H t*(deriv (deriv H) t+2*H t*deriv H t))+
        qarA22Curvature H t*deriv (qarA22Curvature H) t+
        6*(deriv H t*deriv (qarA22Curvature H) t+H t*deriv (deriv (qarA22Curvature H)) t)) t := by
  have h := (hH.differentiable (by simp) t).hasDerivAt
  have h' := ((smooth_deriv hH).differentiable (by simp) t).hasDerivAt
  have hR := qar_a22_curvature_smooth H hH
  have hr := (hR.differentiable (by simp) t).hasDerivAt
  have hr' := ((smooth_deriv hR).differentiable (by simp) t).hasDerivAt
  have hd := ((((hr.mul (h'.add (h.pow 2))).const_mul (-6)).add ((hr.pow 2).div_const 2)).add ((h.mul hr').const_mul 6))
  let F : ℝ→ℝ := fun y=> -6*(qarA22Curvature H y*(deriv H y+(H y)^2))+(qarA22Curvature H y)^2/2+6*(H y*deriv (qarA22Curvature H) y)
  change HasDerivAt F _ t at hd
  have he : F=qarA22R2Rho H := by
    funext y
    dsimp only [F,qarA22R2Rho]
    ring
  rw [he] at hd
  apply hd.congr_deriv
  change -6*(deriv (qarA22Curvature H) t*(deriv H t+(H t)^2)+qarA22Curvature H t*(deriv (deriv H) t+(2:ℝ)*(H t)^(2-1)*deriv H t))+(2:ℝ)*(qarA22Curvature H t)^(2-1)*deriv (qarA22Curvature H) t/2+6*(deriv H t*deriv (qarA22Curvature H) t+H t*deriv (deriv (qarA22Curvature H)) t)=_
  ring

theorem qar_a22_R2_conserved (H : ℝ→ℝ) (hH : Smooth H) :
    qarA22Conserved H (qarA22R2Rho H) (qarA22R2P H) := by
  intro t
  apply (qar_a22_R2_density_derivative H hH t).congr_deriv
  rw [(qar_a22_curvature_derivative H hH t).deriv]
  unfold qarA22R2Rho qarA22R2P
  rw [(qar_a22_curvature_derivative H hH t).deriv]
  unfold qarA22Curvature
  ring

theorem qar_a22_einstein_trace (H : ℝ→ℝ) (t : ℝ) :
    -qarA22EinsteinRho H t+3*qarA22EinsteinP H t= -qarA22Curvature H t := by
  unfold qarA22EinsteinRho qarA22EinsteinP qarA22Curvature; ring

theorem qar_a22_R2_trace (H : ℝ→ℝ) (t : ℝ) :
    -qarA22R2Rho H t+3*qarA22R2P H t=
      -6*(deriv (deriv (qarA22Curvature H)) t+3*H t*deriv (qarA22Curvature H) t) := by
  unfold qarA22R2Rho qarA22R2P
  have h : qarA22Curvature H t=6*(deriv H t+2*(H t)^2) := rfl
  linear_combination (-2*qarA22Curvature H t)*h

-- Three independent component structures on this FLRW class. The choice of
-- finite coefficients is a renormalization condition, not a Hadamard theorem.
def qarA22FiniteRho (H : ℝ→ℝ) (c0 c1 c2 : ℝ) (t : ℝ) : ℝ :=
  c0+c1*qarA22EinsteinRho H t+c2*qarA22R2Rho H t

def qarA22FiniteP (H : ℝ→ℝ) (c0 c1 c2 : ℝ) (t : ℝ) : ℝ :=
  -c0+c1*qarA22EinsteinP H t+c2*qarA22R2P H t

theorem qar_a22_finite_conserved (H : ℝ→ℝ) (hH : Smooth H) (c0 c1 c2 : ℝ) :
    qarA22Conserved H (qarA22FiniteRho H c0 c1 c2) (qarA22FiniteP H c0 c1 c2) :=
  qar_a22_conserved_add H _ _ _ _
    (qar_a22_conserved_add H _ _ _ _ (qar_a22_conserved_cosmological H c0)
      (qar_a22_conserved_scale H _ _ c1 (qar_a22_einstein_conserved H hH)))
    (qar_a22_conserved_scale H _ _ c2 (qar_a22_R2_conserved H hH))

theorem qar_a22_finite_state_difference (H ρ σ : ℝ→ℝ) (c0 c1 c2 t : ℝ) :
    (ρ t+qarA22FiniteRho H c0 c1 c2 t)-(σ t+qarA22FiniteRho H c0 c1 c2 t)=ρ t-σ t := by ring

theorem qar_a22_finite_pressure_difference (H P Q : ℝ→ℝ) (c0 c1 c2 t : ℝ) :
    (P t+qarA22FiniteP H c0 c1 c2 t)-(Q t+qarA22FiniteP H c0 c1 c2 t)=P t-Q t := by ring

theorem qar_a22_finite_preserves_conservation (H ρ P : ℝ→ℝ) (hH : Smooth H) (h : qarA22Conserved H ρ P)
    (c0 c1 c2 : ℝ) : qarA22Conserved H (fun t=>ρ t+qarA22FiniteRho H c0 c1 c2 t) (fun t=>P t+qarA22FiniteP H c0 c1 c2 t) :=
  qar_a22_conserved_add H _ _ _ _ h (qar_a22_finite_conserved H hH c0 c1 c2)

theorem qar_a22_finite_flat_density (c0 c1 c2 t : ℝ) : qarA22FiniteRho (fun _=>0) c0 c1 c2 t=c0 := by
  simp [qarA22FiniteRho,qarA22EinsteinRho,qarA22R2Rho,qarA22Curvature]

theorem qar_a22_finite_flat_pressure (c0 c1 c2 t : ℝ) : qarA22FiniteP (fun _=>0) c0 c1 c2 t= -c0 := by
  have h : qarA22Curvature (fun _=>0)=(fun _=>0) := by
    funext x
    simp [qarA22Curvature]
  have hzero : deriv (fun _ : ℝ=>(0:ℝ))=(fun _=>0) := by
    funext x
    simp
  rw [qarA22FiniteP,qarA22EinsteinP,qarA22R2P,h]
  simp [hzero]


end QBIR49FHT

#print axioms QBIR49FHT.smooth_deriv
#print axioms QBIR49FHT.qar_a22_curvature_smooth
#print axioms QBIR49FHT.qar_a22_curvature_derivative
#print axioms QBIR49FHT.qar_a22_einstein_conserved
#print axioms QBIR49FHT.qar_a22_R2_density_derivative
#print axioms QBIR49FHT.qar_a22_R2_conserved
#print axioms QBIR49FHT.qar_a22_einstein_trace
#print axioms QBIR49FHT.qar_a22_R2_trace
#print axioms QBIR49FHT.qar_a22_finite_conserved
#print axioms QBIR49FHT.qar_a22_finite_state_difference
#print axioms QBIR49FHT.qar_a22_finite_pressure_difference
#print axioms QBIR49FHT.qar_a22_finite_preserves_conservation
#print axioms QBIR49FHT.qar_a22_finite_flat_density
#print axioms QBIR49FHT.qar_a22_finite_flat_pressure

/- R49: EBP package A, general FLRW curvature algebra (physical curvature formulas are inputs). -/
namespace QBIR49EBP
noncomputable def ricci (x y : ℝ) : ℝ := 6*(x+y)
noncomputable def euler (x y : ℝ) : ℝ := 24*x*y
noncomputable def ricciSq (x y : ℝ) : ℝ := 12*(x^2+x*y+y^2)
noncomputable def riemannSq (x y : ℝ) : ℝ := 12*(x^2+y^2)
theorem conformal_weyl_identity (x y : ℝ) :
    riemannSq x y - 2*ricciSq x y + ricci x y^2/3 = 0 := by
  unfold riemannSq ricciSq ricci
  ring
theorem gauss_bonnet_identity (x y : ℝ) :
    riemannSq x y - 4*ricciSq x y + ricci x y^2 = euler x y := by
  unfold riemannSq ricciSq ricci euler
  ring
end QBIR49EBP
#print axioms QBIR49EBP.conformal_weyl_identity
#print axioms QBIR49EBP.gauss_bonnet_identity

/- R50: explicit local geometric trace and finite renormalization separation. -/
namespace QBIR50
open QBIR49FHT QBIR49EBP

theorem curvature_jet (H : ℝ → ℝ) (hH : Smooth H) (t : ℝ) :
    deriv (qarA22Curvature H) t = 6*(deriv (deriv H) t+4*H t*deriv H t) :=
  (qar_a22_curvature_derivative H hH t).deriv

theorem curvature_second_jet (H : ℝ → ℝ) (hH : Smooth H) (t : ℝ) :
    deriv (deriv (qarA22Curvature H)) t =
      6*(deriv (deriv (deriv H)) t+4*(deriv H t)^2+4*H t*deriv (deriv H) t) := by
  have e : deriv (qarA22Curvature H) = fun s => 6*(deriv (deriv H) s+4*H s*deriv H s) :=
    funext (curvature_jet H hH)
  rw [e]
  have h := (hH.differentiable (by simp) t).hasDerivAt
  have h1 := ((smooth_deriv hH).differentiable (by simp) t).hasDerivAt
  have h2 := ((smooth_deriv (smooth_deriv hH)).differentiable (by simp) t).hasDerivAt
  rw [show deriv (fun s => 6*(deriv (deriv H) s+4*H s*deriv H s)) t = _ from
    ((h2.add ((h.const_mul 4).mul h1)).const_mul 6).deriv]
  ring

theorem R2_trace_jet (H : ℝ → ℝ) (hH : Smooth H) (t : ℝ) :
    -qarA22R2Rho H t+3*qarA22R2P H t =
      -36*(deriv (deriv (deriv H)) t+4*(deriv H t)^2+
        7*H t*deriv (deriv H) t+12*(H t)^2*deriv H t) := by
  rw [qar_a22_R2_trace, curvature_second_jet H hH, curvature_jet H hH]
  ring

theorem finite_trace (H : ℝ → ℝ) (c0 c1 c2 t : ℝ) :
    -qarA22FiniteRho H c0 c1 c2 t+3*qarA22FiniteP H c0 c1 c2 t =
      -4*c0-c1*qarA22Curvature H t-
      6*c2*(deriv (deriv (qarA22Curvature H)) t+3*H t*deriv (qarA22Curvature H) t) := by
  unfold qarA22FiniteRho qarA22FiniteP
  linear_combination c1*qar_a22_einstein_trace H t + c2*qar_a22_R2_trace H t

theorem finite_trace_state_cancel (H : ℝ → ℝ) (c0 c1 c2 t r p s q : ℝ) :
    (-(r+qarA22FiniteRho H c0 c1 c2 t)+3*(p+qarA22FiniteP H c0 c1 c2 t))-
    (-(s+qarA22FiniteRho H c0 c1 c2 t)+3*(q+qarA22FiniteP H c0 c1 c2 t)) =
    (-r+3*p)-(-s+3*q) := by ring

theorem euler_flat (H d : ℝ) : euler (d+H^2) (H^2) = 24*(H^2*d+H^4) := by
  unfold euler
  ring

theorem anomaly_state_cancel (A B R m a u v : ℝ) (hm : m ≠ 0) (ha : a ≠ 0)
    (h : A+B*R-m^2/a^2*u = A+B*R-m^2/a^2*v) : u=v := by
  have hn : m^2/a^2 ≠ 0 := div_ne_zero (pow_ne_zero _ hm) (pow_ne_zero _ ha)
  apply (mul_left_cancel₀ hn)
  linarith

theorem highest_derivative_solve (c z H d dd S : ℝ) (hc : c ≠ 0)
    (h : -36*c*(z+4*d^2+7*H*dd+12*H^2*d)=S) :
    z = -S/(36*c)-4*d^2-7*H*dd-12*H^2*d := by
  have hn : 36*c ≠ 0 := mul_ne_zero (by norm_num) hc
  apply (mul_right_cancel₀ hn)
  calc
    z*(36*c) = -S-(4*d^2+7*H*dd+12*H^2*d)*(36*c) := by linear_combination -h
    _ = (-S/(36*c)-4*d^2-7*H*dd-12*H^2*d)*(36*c) := by field_simp [hn]; ring
end QBIR50
#print axioms QBIR50.curvature_jet
#print axioms QBIR50.curvature_second_jet
#print axioms QBIR50.R2_trace_jet
#print axioms QBIR50.finite_trace
#print axioms QBIR50.finite_trace_state_cancel
#print axioms QBIR50.euler_flat
#print axioms QBIR50.anomaly_state_cancel
#print axioms QBIR50.highest_derivative_solve


/- R51: direct FHT distribution and microlocal transfer. -/
namespace QBIR51Distribution
open MeasureTheory Filter Topology
open scoped ENNReal FourierTransform

theorem bounded_memLp {X : Type*} [MeasurableSpace X]
    {F : Type*} [NormedAddCommGroup F] (μ : Measure X)
    (a : X → F) (ha : AEStronglyMeasurable a μ) (C : ℝ)
    (hb : ∀ x, ‖a x‖ ≤ C) : MemLp a ⊤ μ :=
  memLp_top_of_bound ha C (Eventually.of_forall hb)

section Regular
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
variable (μ : Measure X) [μ.HasTemperateGrowth]

-- The distribution is the Mathlib continuous functional, not a formal symbol.
def regular (a : X → F) (ha : MemLp a ⊤ μ) : TemperedDistribution X F :=
  by
  letI : Fact (1 ≤ (⊤ : ℝ≥0∞)) := ⟨by simp⟩
  exact MeasureTheory.Lp.toTemperedDistribution (ha.toLp a)

theorem regular_apply (a : X → F) (ha : MemLp a ⊤ μ) (f : SchwartzMap X ℂ) :
    regular μ a ha f = ∫ x, f x • a x ∂μ := by
  let : Fact (1 ≤ (⊤ : ℝ≥0∞)) := ⟨by simp⟩
  rw [regular,MeasureTheory.Lp.toTemperedDistribution_apply]
  apply integral_congr_ae
  filter_upwards [ha.coeFn_toLp] with x hx
  rw [hx]

theorem regular_congr (a b : X → F) (ha : MemLp a ⊤ μ) (hb : MemLp b ⊤ μ)
    (h : a =ᵐ[μ] b) : regular μ a ha = regular μ b hb := by
  ext f
  rw [regular_apply,regular_apply]
  apply integral_congr_ae
  filter_upwards [h] with x hx
  rw [hx]

-- A bounded density can be integrated against every Schwartz test.
-- The integral is absolutely convergent even for a merely measurable density.
omit [CompleteSpace F] in
theorem bounded_integrable [SecondCountableTopology X] (a : X → F)
    (ha : AEStronglyMeasurable a μ) (C : ℝ) (_hC : 0 ≤ C)
    (hb : ∀ x, ‖a x‖ ≤ C) (f : SchwartzMap X ℂ) :
    Integrable (fun x => f x • a x) μ := by
  have h : Integrable (fun x => C * ‖f x‖) μ := (f.integrable (μ := μ)).norm.const_mul C
  apply h.mono' (f.continuous.aestronglyMeasurable.smul ha)
  apply Eventually.of_forall
  intro x
  change ‖f x • a x‖ ≤ C * ‖f x‖
  rw [norm_smul]
  calc
    ‖f x‖ * ‖a x‖ ≤ ‖f x‖ * C := mul_le_mul_of_nonneg_left (hb x) (norm_nonneg _)
    _ = C * ‖f x‖ := mul_comm _ _

theorem regular_bound [SecondCountableTopology X] (a : X → F) (ha : MemLp a ⊤ μ)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ x, ‖a x‖ ≤ C) (f : SchwartzMap X ℂ) :
    ‖regular μ a ha f‖ ≤ C * (∫ x, ‖f x‖ ∂μ) := by
  rw [regular_apply]
  calc
    _ ≤ ∫ x, ‖f x • a x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, C * ‖f x‖ ∂μ := by
      apply integral_mono (bounded_integrable μ a ha.aestronglyMeasurable C hC hb f).norm
        ((f.integrable (μ := μ)).norm.const_mul C)
      intro x
      change ‖f x • a x‖ ≤ C * ‖f x‖
      rw [norm_smul,mul_comm C]
      exact mul_le_mul_of_nonneg_left (hb x) (norm_nonneg _)
    _ = _ := integral_const_mul _ _

theorem regular_add [SecondCountableTopology X] (a b : X → F)
    (ha : MemLp a ⊤ μ) (hb : MemLp b ⊤ μ) (hab : MemLp (a+b) ⊤ μ)
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h₁ : ∀ x, ‖a x‖ ≤ A) (h₂ : ∀ x, ‖b x‖ ≤ B) :
    regular μ (a+b) hab = regular μ a ha + regular μ b hb := by
  ext f
  change regular μ (a+b) hab f = regular μ a ha f + regular μ b hb f
  rw [regular_apply,regular_apply,regular_apply]
  simp only [Pi.add_apply,smul_add]
  exact integral_add (bounded_integrable μ a ha.aestronglyMeasurable A hA h₁ f)
    (bounded_integrable μ b hb.aestronglyMeasurable B hB h₂ f)

theorem regular_sub [SecondCountableTopology X] (a b : X → F)
    (ha : MemLp a ⊤ μ) (hb : MemLp b ⊤ μ) (hab : MemLp (a-b) ⊤ μ)
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h₁ : ∀ x, ‖a x‖ ≤ A) (h₂ : ∀ x, ‖b x‖ ≤ B) :
    regular μ (a-b) hab = regular μ a ha - regular μ b hb := by
  ext f
  change regular μ (a-b) hab f = regular μ a ha f - regular μ b hb f
  rw [regular_apply,regular_apply,regular_apply]
  simp only [Pi.sub_apply,smul_sub]
  exact integral_sub (bounded_integrable μ a ha.aestronglyMeasurable A hA h₁ f)
    (bounded_integrable μ b hb.aestronglyMeasurable B hB h₂ f)

end Regular

section Fourier
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

-- Fixed-time spatial separation kernels, in coordinates dual to k/(2π).
def spatialKernel (a : X → F) (ha : MemLp a ⊤ volume) : TemperedDistribution X F :=
  FourierTransformInv.fourierInv (regular volume a ha)

theorem spatial_kernel_apply (a : X → F) (ha : MemLp a ⊤ volume) (f : SchwartzMap X ℂ) :
    spatialKernel a ha f = ∫ k, (FourierTransformInv.fourierInv f : SchwartzMap X ℂ) k • a k := by
  rw [spatialKernel,TemperedDistribution.fourierInv_apply,regular_apply]

theorem spatial_kernel_congr (a b : X → F) (ha : MemLp a ⊤ volume) (hb : MemLp b ⊤ volume)
    (h : a =ᵐ[volume] b) : spatialKernel a ha = spatialKernel b hb := by
  unfold spatialKernel
  rw [regular_congr volume a b ha hb h]

theorem spatial_kernel_sub (a b : X → F) (ha : MemLp a ⊤ volume) (hb : MemLp b ⊤ volume)
    (hab : MemLp (a-b) ⊤ volume) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h₁ : ∀ x, ‖a x‖ ≤ A) (h₂ : ∀ x, ‖b x‖ ≤ B) :
    spatialKernel (a-b) hab = spatialKernel a ha - spatialKernel b hb := by
  ext f
  change spatialKernel (a-b) hab f = spatialKernel a ha f - spatialKernel b hb f
  simp only [spatial_kernel_apply,Pi.sub_apply,smul_sub]
  exact integral_sub (bounded_integrable volume a ha.aestronglyMeasurable A hA h₁ _)
    (bounded_integrable volume b hb.aestronglyMeasurable B hB h₂ _)

end Fourier
end QBIR51Distribution

namespace QBIR51Microlocal
open MeasureTheory Filter Topology FHTN3Wavefront FHTN2Microlocal
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

-- A regularity witness works on an open neighbourhood in phase space.
omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem regularAt_neighbourhood (u : TemperedDistribution X ℂ) (x ξ : X)
    (h : RegularAt u x ξ) : ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ ξ ∈ V ∧
      ∀ y ∈ U, ∀ η ∈ V, RegularAt u y η := by
  obtain ⟨χ,hχ,Γ,hΓ,hξ,hR⟩ := h
  obtain ⟨U,hU,hUopen,hx⟩ := eventually_nhds_iff.mp hχ
  refine ⟨U,Γ,hUopen,hΓ.1,hx,hξ,?_⟩
  intro y hy η hη
  refine ⟨χ,?_,Γ,hΓ,hη,hR⟩
  exact Filter.mem_of_superset (hUopen.mem_nhds hy) hU

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem regular_open (u : TemperedDistribution X ℂ) : IsOpen {p : X × X | RegularAt u p.1 p.2} := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  obtain ⟨U,V,hU,hV,hx,hξ,h⟩ := regularAt_neighbourhood u p.1 p.2 hp
  apply Filter.mem_of_superset ((hU.prod hV).mem_nhds (show p ∈ U ×ˢ V from ⟨hx,hξ⟩))
  intro q hq
  exact h q.1 hq.1 q.2 hq.2

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem singular_closed (u : TemperedDistribution X ℂ) : IsClosed {p : X × X | ¬ RegularAt u p.1 p.2} :=
  (regular_open u).isClosed_compl

theorem smooth_difference_of_regular (u v : TemperedDistribution X ℂ) (K : X → ℂ)
    (hK : MemLp K ⊤ (volume : Measure X))
    (h : u-v = QBIR51Distribution.regular volume K hK) : SmoothDifference u v K := by
  intro f _
  change (u-v) f = _
  rw [h,QBIR51Distribution.regular_apply]
  rfl

theorem wavefront_regular_transfer (u v : TemperedDistribution X ℂ) (K : X → ℂ)
    (hK : MemLp K ⊤ (volume : Measure X))
    (hs : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) K)
    (h : u-v = QBIR51Distribution.regular volume K hK) : wavefront u = wavefront v :=
  wavefront_smooth_transfer u v K hs (smooth_difference_of_regular u v K hK h)

end QBIR51Microlocal
#print axioms QBIR51Distribution.bounded_memLp
#print axioms QBIR51Distribution.regular_apply
#print axioms QBIR51Distribution.regular_congr
#print axioms QBIR51Distribution.bounded_integrable
#print axioms QBIR51Distribution.regular_bound
#print axioms QBIR51Distribution.regular_add
#print axioms QBIR51Distribution.regular_sub
#print axioms QBIR51Distribution.spatial_kernel_apply
#print axioms QBIR51Distribution.spatial_kernel_congr
#print axioms QBIR51Distribution.spatial_kernel_sub
#print axioms QBIR51Microlocal.regularAt_neighbourhood
#print axioms QBIR51Microlocal.regular_open
#print axioms QBIR51Microlocal.singular_closed
#print axioms QBIR51Microlocal.smooth_difference_of_regular
#print axioms QBIR51Microlocal.wavefront_regular_transfer


/-! R52: FHT comparison and summable memory estimates. Generic family_sum adapted from FHTN413ModePairs. -/
namespace QBIR52
open Set Filter Topology MeasureTheory QBIR48
open scoped BigOperators Topology
theorem dominate {F F' G G' : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (hF : ContinuousOn F (Icc 0 t))
    (hG : ContinuousOn G (Icc 0 t)) (dF : ∀ s ∈ Ioo 0 t, HasDerivAt F (F' s) s)
    (dG : ∀ s ∈ Ioo 0 t, HasDerivAt G (G' s) s) (hb : ∀ s ∈ Ioo 0 t, |F' s| ≤ G' s)
    (F0 : F 0 = 0) (G0 : G 0 = 0) : |F t| ≤ G t := by
  have z0 : (0 : ℝ) ∈ Icc 0 t := ⟨le_refl _, ht⟩
  have z1 : t ∈ Icc 0 t := ⟨ht, le_refl _⟩
  have k1 : ∀ s ∈ Ioo 0 t, HasDerivAt (fun r : ℝ => F r - G r) (F' s - G' s) s := fun s hs =>
    (dF s hs).sub (dG s hs)
  have k2 : ∀ s ∈ Ioo 0 t, HasDerivAt (fun r : ℝ => -F r - G r) (-F' s - G' s) s := fun s hs =>
    (dF s hs).neg.sub (dG s hs)
  have a1 : AntitoneOn (fun r : ℝ => F r - G r) (Icc 0 t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t) (hF.sub hG) ?_ ?_
    · rw [interior_Icc]
      exact fun s hs => (k1 s hs).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      rw [(k1 s hs).deriv]
      linarith [(abs_le.1 (hb s hs)).2]
  have a2 : AntitoneOn (fun r : ℝ => -F r - G r) (Icc 0 t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t) (hF.neg.sub hG) ?_ ?_
    · rw [interior_Icc]
      exact fun s hs => (k2 s hs).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      rw [(k2 s hs).deriv]
      linarith [(abs_le.1 (hb s hs)).1]
  have b1 : F t - G t ≤ F 0 - G 0 := a1 z0 z1 ht
  have b2 : -F t - G t ≤ -F 0 - G 0 := a2 z0 z1 ht
  rw [F0, G0] at b1 b2
  rw [abs_le]
  constructor
  · linarith
  · linarith


theorem pr_tsum {ι : Type*} {f g b : ι → ℝ} {d : ℝ} (hb : Summable b)
    (h : ∀ n, Pr (b n) d (f n) (g n)) :
    Pr (∑' n, b n) d (∑' n, f n) (∑' n, g n) := by
  have hf : ∀ n, ‖f n‖ ≤ b n := fun n => by
    rw [Real.norm_eq_abs]
    exact (h n).1
  have hg : ∀ n, ‖g n‖ ≤ b n := fun n => by
    rw [Real.norm_eq_abs]
    exact (h n).2.1
  have hs : ∀ n, ‖f n - g n‖ ≤ b n * d := fun n => by
    rw [Real.norm_eq_abs]
    exact (h n).2.2
  have sf : Summable f := Summable.of_norm_bounded hb hf
  have sg : Summable g := Summable.of_norm_bounded hb hg
  have e : ∑' n, (f n - g n) = ∑' n, f n - ∑' n, g n := (sf.hasSum.sub sg.hasSum).tsum_eq
  refine ⟨?_, ?_, ?_⟩
  · rw [← Real.norm_eq_abs]
    exact tsum_of_norm_bounded hb.hasSum hf
  · rw [← Real.norm_eq_abs]
    exact tsum_of_norm_bounded hb.hasSum hg
  · rw [← e, ← Real.norm_eq_abs]
    exact tsum_of_norm_bounded (hb.hasSum.mul_right d) hs

theorem pr_sum {ι : Type*} [Fintype ι] {f g b : ι → ℝ} {d : ℝ}
    (h : ∀ n, Pr (b n) d (f n) (g n)) : Pr (∑ n, b n) d (∑ n, f n) (∑ n, g n) := by
  have p := pr_tsum (hasSum_fintype b).summable h
  rw [tsum_fintype, tsum_fintype, tsum_fintype] at p
  exact p


theorem pr_tail {C q d x y : ℝ} (hd : 0 ≤ d) (q0 : 0 ≤ q) (h : Pr (C * q ^ 3) d x y) :
    Pr (C * (q ^ 4 + q ^ 5)) d (x * q) (y * q) := by
  have p := pr_scale (s := q) (τ := q) h (abs_of_nonneg q0).le
  rw [mul_comm q x, mul_comm q y] at p
  refine pr_mono hd ?_ p
  have r := mul_nonneg (pr_nonneg h) (sq_nonneg q)
  have e : C * (q ^ 4 + q ^ 5) = q * (C * q ^ 3) + C * q ^ 3 * q ^ 2 := by ring
  rw [e]
  linarith

structure Twin (R t : ℝ) (g f D b : ℝ → ℝ) : Prop where
  cg : Continuous g
  cf : Continuous f
  bg : ∀ s, 0 ≤ s → |g s| ≤ R
  bf : ∀ s, 0 ≤ s → |f s| ≤ R
  D0 : D 0 = 0
  dD : ∀ s, HasDerivAt D (b s) s
  b0 : ∀ s, 0 ≤ s → 0 ≤ b s
  near : ∀ r ∈ Icc 0 t, |g r - f r| ≤ b r

theorem twin_self {R t : ℝ} {g : ℝ → ℝ} (cg : Continuous g) (bg : ∀ s, 0 ≤ s → |g s| ≤ R) :
    Twin R t g g (fun _ => 0) (fun _ => 0) :=
  ⟨cg, cg, bg, bg, rfl, fun s => hasDerivAt_const s 0, fun _ _ => le_refl _, fun r _ =>
    le_of_eq (by rw [sub_self, abs_zero])⟩


section
variable {δ ι : Type*} [Fintype δ]
theorem family_sum {R T : ℝ} {c : δ → ℝ} {B : δ → ι → ℝ} {term : (ℝ → ℝ) → δ → ι → ℝ → ℝ}
    (sb : ∀ j, Summable (B j)) (hR : 0 ≤ R) (hT : 0 ≤ T)
    (cont : ∀ g, Continuous g → ∀ j n, ContinuousOn (term g j n) (Icc 0 T))
    (one : ∀ t ∈ Icc 0 T, ∀ g f D b : ℝ → ℝ, Twin R t g f D b → ∀ j n,
      Pr (B j n) (D t) (term g j n t)
        (term f j n t)) (κ : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧
      (∀ g, Continuous g → (∀ s, 0 ≤ s → |g s| ≤ R) →
        ContinuousOn (fun t => κ * ∑ j, c j * ∑' n : ι, term g j n t) (Icc 0 T)) ∧
      ∀ t ∈ Icc 0 T, ∀ g f D b : ℝ → ℝ, Twin R t g f D b →
        Pr L (D t) (κ * ∑ j, c j * ∑' n : ι, term g j n t)
          (κ * ∑ j, c j * ∑' n : ι, term f j n t) := by
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = |κ| * ∑ j, |c j| * ∑' n : ι, B j n := ⟨_, rfl⟩
  have both : ∀ t ∈ Icc 0 T, ∀ g f D b : ℝ → ℝ, Twin R t g f D b →
      Pr L (D t) (κ * ∑ j, c j * ∑' n : ι, term g j n t)
        (κ * ∑ j, c j * ∑' n : ι, term f j n t) := by
    intro t ht g f D b W
    have p : ∀ j : δ, Pr (|c j| * ∑' n : ι, B j n) (D t)
        (c j * ∑' n : ι, term g j n t) (c j * ∑' n : ι, term f j n t) := fun j =>
      pr_scale (s := c j) (τ := |c j|) (pr_tsum (sb j) fun n => one t ht g f D b W j n)
        (le_refl _)
    have q := pr_scale (s := κ) (τ := |κ|) (pr_sum p) (le_refl _)
    rw [hL]
    exact q
  have zero : ∀ s : ℝ, 0 ≤ s → |(fun _ : ℝ => (0 : ℝ)) s| ≤ R := by
    intro s _
    change |(0 : ℝ)| ≤ R
    rw [abs_zero]
    exact hR
  refine ⟨L, pr_nonneg (both 0 ⟨le_refl _, hT⟩ _ _ _ _ (twin_self continuous_const zero)),
    fun g cg bg => ?_, both⟩
  have o : ∀ j : δ, ContinuousOn (fun t : ℝ => ∑' n : ι, term g j n t) (Icc 0 T) := by
    intro j
    refine continuousOn_tsum (fun n => cont g cg j n) (sb j) fun n t ht => ?_
    rw [Real.norm_eq_abs]
    exact (one t ht g g _ _ (twin_self cg bg) j n).1
  exact continuousOn_const.mul (continuousOn_finsetSum _ fun j _ => continuousOn_const.mul (o j))
end
end QBIR52
#print axioms QBIR52.dominate
#print axioms QBIR52.pr_tsum
#print axioms QBIR52.pr_sum
#print axioms QBIR52.pr_tail
#print axioms QBIR52.twin_self
#print axioms QBIR52.family_sum


/-! R53: FHT N209/N210 summation error transfer and finite low-mode completion. -/
namespace QBIR53
open scoped BigOperators
theorem approx_sum {ι : Type*} {G A E : ι → ℝ} (sA : Summable A) (sE : Summable E)
    (h : ∀ i, |G i - A i| ≤ E i) : Summable G ∧ |∑' i, G i - ∑' i, A i| ≤ ∑' i, E i := by
  have hs : ∀ i, ‖G i - A i‖ ≤ E i := fun i => by
    rw [Real.norm_eq_abs]
    exact h i
  have sd : Summable fun i => G i - A i := Summable.of_norm_bounded sE hs
  have sG : Summable G := (sd.add sA).congr fun i => sub_add_cancel (G i) (A i)
  refine ⟨sG, ?_⟩
  have e : ∑' i, (G i - A i) = ∑' i, G i - ∑' i, A i := (sG.hasSum.sub sA.hasSum).tsum_eq
  rw [← e, ← Real.norm_eq_abs]
  exact tsum_of_norm_bounded sE.hasSum hs


theorem summable_of_step {ι : Type*} {G : ι → ℝ} {w : ℝ} (hw : 0 < w)
    (h : Summable fun i => w * G i) : Summable G := by
  refine (h.mul_left w⁻¹).congr fun i => ?_
  rw [← mul_assoc, inv_mul_cancel₀ hw.ne', one_mul]

/-- One step of the iteration: the sum of w G against its main part. -/
theorem step_approx {ι : Type*} {G A E : ι → ℝ} {w a b : ℝ} (hw : 0 < w) (sA : Summable A)
    (sE : Summable E) (h : ∀ i, |w * G i - A i| ≤ E i) (hA : |w * ∑' i, A i - a| ≤ b) {c : ℝ}
    (hE : w * ∑' i, E i ≤ c) :
    Summable G ∧ |w * (w * ∑' i, G i) - a| ≤ c + b := by
  obtain ⟨s, d⟩ := approx_sum (G := fun i => w * G i) sA sE h
  refine ⟨summable_of_step hw s, ?_⟩
  have d2 : |w * ∑' i, G i - ∑' i, A i| ≤ ∑' i, E i := by
    rw [← tsum_mul_left]
    exact d
  have e : w * (w * ∑' i, G i) - a =
      w * (w * ∑' i, G i - ∑' i, A i) + (w * ∑' i, A i - a) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos hw]
  have d3 := mul_le_mul_of_nonneg_left d2 hw.le
  linarith


theorem summable_of_tail {ι : Type*} [DecidableEq ι] {k : ι → ℝ} {K2 : ℝ} {f : ι → ℝ} (S : Finset ι)
    (hS : ∀ n, n ∈ S ↔ k n ≤ K2)
    (ht : Summable (fun n => if K2 < k n then f n else 0)) : Summable f := by
  have s1 : Summable (fun n => if n ∈ S then f n else 0) :=
    summable_of_ne_finset_zero (s := S) (fun n hn => by simp only [hn, ↓reduceIte])
  refine (s1.add ht).congr fun n => ?_
  by_cases h : n ∈ S
  · have h' : ¬ K2 < k n := not_lt.2 ((hS n).1 h)
    simp only [h, h', ↓reduceIte, add_zero]
  · have h' : K2 < k n := not_le.1 (fun c => h ((hS n).2 c))
    simp only [h, h', ↓reduceIte, zero_add]
end QBIR53
#print axioms QBIR53.approx_sum
#print axioms QBIR53.summable_of_step
#print axioms QBIR53.step_approx
#print axioms QBIR53.summable_of_tail


/-! R54: FHT window estimates, derivative jets and dominated differentiation. -/
namespace QBIR54
open Set Filter Topology MeasureTheory QBIR48 QBIR52
open scoped BigOperators Interval Topology
structure Window (φ φ1 : ℝ → ℝ) (F : ℝ) : Prop where
  der : ∀ r, HasDerivAt φ (φ1 r) r
  cont1 : Continuous φ1
  nonneg : ∀ r, 0 ≤ φ r
  left : φ 0 = 0
  right : φ 1 = 0
  mass : ∫ r in (0 : ℝ)..1, φ r = 1
  low : 1 ≤ F
  top : ∀ r ∈ Icc (0 : ℝ) 1, φ r ≤ F
  top1 : ∀ r ∈ Icc (0 : ℝ) 1, |φ1 r| ≤ F

/-- A mass that starts at zero with speed μ and has a continuous third derivative. -/
structure Track (μ : ℝ) (M M1 M2 M3 : ℝ → ℝ) : Prop where
  d1 : ∀ t, HasDerivAt M (M1 t) t
  d2 : ∀ t, HasDerivAt M1 (M2 t) t
  d3 : ∀ t, HasDerivAt M2 (M3 t) t
  z0 : M 0 = 0
  z1 : M1 0 = μ
  z2 : M2 0 = 0

/-- Two paths with distance d. -/
structure Two (K d : ℝ) (M M1 M2 M3 N N1 N2 N3 : ℝ → ℝ) : Prop where
  p0 : ∀ t ∈ Icc (0 : ℝ) 1, Pr K d (M t) (N t)
  p1 : ∀ t ∈ Icc (0 : ℝ) 1, Pr K d (M1 t) (N1 t)
  p2 : ∀ t ∈ Icc (0 : ℝ) 1, Pr K d (M2 t) (N2 t)
  p3 : ∀ t ∈ Ioo (0 : ℝ) 1, Pr K d (M3 t) (N3 t)

theorem Window.cont {φ φ1 : ℝ → ℝ} {F : ℝ} (W : Window φ φ1 F) : Continuous φ :=
  continuous_iff_continuousAt.2 fun t => (W.der t).continuousAt

section PathCont

variable {μ : ℝ} {M M1 M2 M3 : ℝ → ℝ}

theorem Track.c0 (P : Track μ M M1 M2 M3) : Continuous M :=
  continuous_iff_continuousAt.2 fun t => (P.d1 t).continuousAt

theorem Track.c1 (P : Track μ M M1 M2 M3) : Continuous M1 :=
  continuous_iff_continuousAt.2 fun t => (P.d2 t).continuousAt

theorem Track.c2 (P : Track μ M M1 M2 M3) : Continuous M2 :=
  continuous_iff_continuousAt.2 fun t => (P.d3 t).continuousAt

end PathCont

/-! ### Two simple estimates for pairs -/

theorem grow_to {f f1 : ℝ → ℝ} {B t : ℝ} (h : ∀ t, HasDerivAt f (f1 t) t) (ht : 0 ≤ t)
    (hb : ∀ s ∈ Ioo (0 : ℝ) t, |f1 s| ≤ B) : |f t - f 0| ≤ B * t := by
  have d : ∀ s : ℝ, HasDerivAt (fun r : ℝ => f r - f 0) (f1 s) s := fun s => (h s).sub_const (f 0)
  have g : ∀ s : ℝ, HasDerivAt (fun r : ℝ => B * r) B s := by
    intro s
    have a := (hasDerivAt_id' s).const_mul B
    rw [mul_one] at a
    exact a
  have cf : Continuous fun r : ℝ => f r - f 0 :=
    continuous_iff_continuousAt.2 fun s => (d s).continuousAt
  have cg : Continuous fun r : ℝ => B * r := continuous_const.mul continuous_id
  exact dominate (F := fun r : ℝ => f r - f 0) (F' := f1) (G := fun r : ℝ => B * r)
    (G' := fun _ => B) ht cf.continuousOn cg.continuousOn (fun s _ => d s) (fun s _ => g s)
    hb (sub_self _) (mul_zero B)

theorem grow_one {f f1 : ℝ → ℝ} {B : ℝ} (h : ∀ t, HasDerivAt f (f1 t) t)
    (hb : ∀ t ∈ Ioo (0 : ℝ) 1, |f1 t| ≤ B) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    |f t - f 0| ≤ B * t :=
  grow_to h ht.1 fun s hs => hb s ⟨hs.1, hs.2.trans_le ht.2⟩

theorem pr_grow {f f1 g g1 : ℝ → ℝ} {B d : ℝ} (hf : ∀ t, HasDerivAt f (f1 t) t)
    (hg : ∀ t, HasDerivAt g (g1 t) t) (h : ∀ t ∈ Ioo (0 : ℝ) 1, Pr B d (f1 t) (g1 t)) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : Pr (B * t) d (f t - f 0) (g t - g 0) := by
  refine ⟨grow_one hf (fun s hs => (h s hs).1) ht, grow_one hg (fun s hs => (h s hs).2.1) ht, ?_⟩
  have k := grow_one (f := fun s : ℝ => f s - g s) (f1 := fun s : ℝ => f1 s - g1 s)
    (fun s => (hf s).fun_sub (hg s)) (fun s hs => (h s hs).2.2) ht
  have e : f t - f 0 - (g t - g 0) = f t - g t - (f 0 - g 0) := by ring
  rw [e]
  exact k.trans (le_of_eq (by ring))

theorem int_le {f : ℝ → ℝ} {B : ℝ} (h : ∀ r ∈ Icc (0 : ℝ) 1, |f r| ≤ B) :
    |∫ r in (0 : ℝ)..1, f r| ≤ B := by
  have k := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := B)
    (f := f) (fun r hr => by
      rw [uIoc_of_le zero_le_one] at hr
      rw [Real.norm_eq_abs]
      exact h r ⟨hr.1.le, hr.2⟩)
  rw [Real.norm_eq_abs, sub_zero, abs_one, mul_one] at k
  exact k

theorem pr_int {f g : ℝ → ℝ} {B d : ℝ} (cf : Continuous f) (cg : Continuous g)
    (h : ∀ r ∈ Icc (0 : ℝ) 1, Pr B d (f r) (g r)) :
    Pr B d (∫ r in (0 : ℝ)..1, f r) (∫ r in (0 : ℝ)..1, g r) := by
  refine ⟨int_le fun r hr => (h r hr).1, int_le fun r hr => (h r hr).2.1, ?_⟩
  have i1 : IntervalIntegrable f MeasureTheory.volume 0 1 := cf.intervalIntegrable 0 1
  have i2 : IntervalIntegrable g MeasureTheory.volume 0 1 := cg.intervalIntegrable 0 1
  rw [← intervalIntegral.integral_sub i1 i2]
  exact int_le fun r hr => (h r hr).2.2

/-- Weighted with the window. -/
theorem pr_weight {φ φ1 : ℝ → ℝ} {F : ℝ} (W : Window φ φ1 F) {r x y B d : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) (h : Pr B d x y) : Pr (F * B) d (φ r * x) (φ r * y) :=
  pr_scale h (by rw [abs_of_nonneg (W.nonneg r)]; exact W.top r hr)

theorem pr_min {A B d x y : ℝ} (h : Pr A d x y) (g : Pr B d x y) : Pr (min A B) d x y := by
  rcases le_total A B with l | l
  · rw [min_eq_left l]
    exact h
  · rw [min_eq_right l]
    exact g

def Jet (p q : ℝ) (F : ℝ → ℝ) : Prop :=
  ∃ D : ℕ → ℝ → ℝ, D 0 = F ∧ ∀ n, ∀ x ∈ Icc p q, HasDerivAt (D n) (D (n + 1) x) x

theorem Jet.next {p q : ℝ} {F : ℝ → ℝ} (J : Jet p q F) :
    ∃ F1 : ℝ → ℝ, Jet p q F1 ∧ ∀ x ∈ Icc p q, HasDerivAt F (F1 x) x := by
  obtain ⟨D, h0, d⟩ := J
  refine ⟨D 1, ⟨fun n => D (n + 1), rfl, fun n => d (n + 1)⟩, fun x hx => ?_⟩
  have k := d 0 x hx
  rw [h0] at k
  exact k

theorem Jet.bounded {p q : ℝ} {F : ℝ → ℝ} (J : Jet p q F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Icc p q, |F x| ≤ C := by
  obtain ⟨F1, -, d⟩ := J.next
  have c : ContinuousOn F (Icc p q) := fun x hx => (d x hx).continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn c
  refine ⟨max C 0, le_max_right _ _, fun x hx => ?_⟩
  have k := hC x hx
  rw [Real.norm_eq_abs] at k
  exact k.trans (le_max_left _ _)

theorem jet_inv {p : ℝ} (hp : 0 < p) (q : ℝ) : Jet p q (fun x => x⁻¹) := by
  refine ⟨fun n x => (-1) ^ n * (n.factorial : ℝ) * (x ^ (n + 1))⁻¹, ?_, fun n x hx => ?_⟩
  · funext x
    simp
  · have x0 : x ≠ 0 := (hp.trans_le hx.1).ne'
    have e : x * x⁻¹ = 1 := mul_inv_cancel₀ x0
    have d := ((hasDerivAt_pow (n + 1) x).fun_inv (pow_ne_zero _ x0)).const_mul
      ((-1) ^ n * (n.factorial : ℝ))
    refine d.congr_deriv ?_
    change _ = (-1 : ℝ) ^ (n + 1) * ((n + 1).factorial : ℝ) * (x ^ (n + 1 + 1))⁻¹
    rw [Nat.factorial_succ, Nat.add_sub_cancel, Nat.cast_mul, div_eq_mul_inv, ← inv_pow, ← inv_pow,
      ← inv_pow]
    have e2 : x ^ n * x⁻¹ ^ n = 1 := by rw [← mul_pow, e, one_pow]
    rw [show (x⁻¹ ^ (n + 1)) ^ 2 = x⁻¹ ^ n * x⁻¹ ^ (n + 1 + 1) by ring, pow_succ (-1 : ℝ) n]
    linear_combination (-((-1) ^ n * (n.factorial : ℝ) * ((n + 1 : ℕ) : ℝ) *
      x⁻¹ ^ (n + 1 + 1))) * e2

theorem jet_log {p : ℝ} (hp : 0 < p) (q : ℝ) : Jet p q Real.log := by
  obtain ⟨D, h0, d⟩ := jet_inv hp q
  refine ⟨fun n => match n with
    | 0 => Real.log
    | n + 1 => D n, rfl, fun n x hx => ?_⟩
  cases n with
  | zero =>
    have k := Real.hasDerivAt_log (hp.trans_le hx.1).ne'
    have e : D 0 x = x⁻¹ := by rw [h0]
    change HasDerivAt Real.log (D 0 x) x
    rw [e]
    exact k
  | succ n => exact d n x hx

theorem jet_smooth {F : ℝ → ℝ} (h : ∀ n : ℕ, ContDiff ℝ n F) (p q : ℝ) : Jet p q F := by
  refine ⟨fun n => iteratedDeriv n F, iteratedDeriv_zero, fun n x _ => ?_⟩
  have k := (h (n + 1)).differentiable_iteratedDeriv n (by exact_mod_cast Nat.lt_succ_self n)
  have m := (k x).hasDerivAt
  rw [← iteratedDeriv_succ] at m
  exact m

theorem sum_deriv {ι : Type*} {A B : ℝ} {f g : ι → ℝ → ℝ} {u v : ι → ℝ}
    (su : Summable u) (sv : Summable v)
    (hf : ∀ i t, t ∈ Ioo A B → |f i t| ≤ u i)
    (hg : ∀ i t, t ∈ Ioo A B → |g i t| ≤ v i)
    (d : ∀ i t, t ∈ Ioo A B → HasDerivAt (f i) (g i t) t)
    {t : ℝ} (ht : t ∈ Ioo A B) :
    HasDerivAt (fun t => ∑' i, f i t) (∑' i, g i t) t := by
  refine hasDerivAt_tsum_of_isPreconnected (u := v) (g := f) (g' := g)
    sv isOpen_Ioo isPreconnected_Ioo (fun i s hs => d i s hs) (fun i s hs => ?_) ht ?_ ht
  · rw [Real.norm_eq_abs]
    exact hg i s hs
  · refine Summable.of_norm_bounded su fun i => ?_
    rw [Real.norm_eq_abs]
    exact hf i t ht

end QBIR54
#print axioms QBIR54.Window.cont
#print axioms QBIR54.Track.c0
#print axioms QBIR54.Track.c1
#print axioms QBIR54.Track.c2
#print axioms QBIR54.grow_to
#print axioms QBIR54.grow_one
#print axioms QBIR54.pr_grow
#print axioms QBIR54.int_le
#print axioms QBIR54.pr_int
#print axioms QBIR54.pr_weight
#print axioms QBIR54.pr_min
#print axioms QBIR54.Jet.next
#print axioms QBIR54.Jet.bounded
#print axioms QBIR54.jet_inv
#print axioms QBIR54.jet_log
#print axioms QBIR54.jet_smooth
#print axioms QBIR54.sum_deriv


namespace QBIR55
open MeasureTheory Filter
open scoped ENNReal BigOperators Topology
theorem integral_constant_bound {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : X → ℝ≥0∞) (C : ℝ≥0∞) (h : ∀ x, f x ≤ C) :
    (∫⁻ x, f x ∂μ) ≤ C * μ Set.univ := by
  simpa only [lintegral_const] using (lintegral_mono (μ := μ) (g := fun _ => C) h)

theorem integral_finite_bound {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : X → ℝ≥0∞) (C : ℝ≥0∞) (h : ∀ x, f x ≤ C)
    (hc : C ≠ ⊤) (hm : μ Set.univ ≠ ⊤) : (∫⁻ x, f x ∂μ) ≠ ⊤ := by
  exact ne_of_lt ((integral_constant_bound μ f C h).trans_lt
    (lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top hc hm)))

theorem integral_two_regions {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) (f : X → ℝ≥0∞) (a b : ℝ≥0∞)
    (ha : (∫⁻ x, f x ∂μ) ≤ a) (hb : (∫⁻ x, f x ∂ν) ≤ b) :
    (∫⁻ x, f x ∂(μ+ν)) ≤ a+b := by
  rw [lintegral_add_measure]
  exact add_le_add ha hb

theorem integral_shell_sum {X : Type*} [MeasurableSpace X]
    (μ : ℕ → Measure X) (f : X → ℝ≥0∞) (b : ℕ → ℝ≥0∞)
    (h : ∀ n, (∫⁻ x, f x ∂(μ n)) ≤ b n) (hb : (∑' n, b n) ≠ ⊤) :
    (∫⁻ x, f x ∂(Measure.sum μ)) ≠ ⊤ := by
  rw [lintegral_sum_measure]
  exact ne_of_lt ((tsum_le_tsum h).trans_lt (lt_top_iff_ne_top.mpr hb))

-- Dyadic majorant: genuine infinite series, not just finite partial sums.
theorem summable_shell_majorant (a : ℕ → ℝ) (C D r t : ℝ)
    (hr : 0 ≤ r) (hr1 : r < 1) (ht : 0 ≤ t) (ht1 : t < 1)
    (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, a n ≤ C*r^n+D*t^n) : Summable a := by
  have hs := ((summable_geometric_of_lt_one hr hr1).mul_left C).add
    ((summable_geometric_of_lt_one ht ht1).mul_left D)
  exact hs.of_nonneg_of_le ha hb

theorem weighted_sequence_bound (a b w : ℕ → ℝ)
    (hw : ∀ n, 0 ≤ w n) (ha : ∀ n, 0 ≤ a n)
    (hab : ∀ n, a n ≤ b n) (hs : Summable (fun n => w n*b n)) :
    Summable (fun n => w n*a n) := by
  exact hs.of_nonneg_of_le (fun n => mul_nonneg (hw n) (ha n))
    (fun n => mul_le_mul_of_nonneg_left (hab n) (hw n))

theorem c_geometry_kinematic_identity (H dH k x y : ℝ)
    (hx : x=H^2+k) (hy : y=H^2+dH) :
    2*H*dH-2*H*k=2*H*(y-x) := by
  rw [hx, hy]
  ring

theorem c_conformal_stress_trace (B x y r : ℝ) :
    -r+3*((r-B*x*y)/3) = -B*x*y := by ring

theorem c_conformal_conservation (B H x y a D dx : ℝ) (_ha : a ≠ 0)
    (hx : dx=2*H*(y-x)) :
    B/2*x*dx-4*H*(D/a^4)+4*H*(B*x^2/4+D/a^4)-H*B*x*y=0 := by
  rw [hx]
  ring

theorem c_friedmann_reduction (g B x L C a D : ℝ) :
    3*x=3*L+3*C/a^4+g*(B*x^2/4+D/a^4) ↔
    (g*B/12)*x^2-x+L+(C+g*D/3)/a^4=0 := by
  constructor
  · intro h
    rw [add_div]
    ring_nf at h ⊢
    linarith
  · intro h
    rw [add_div] at h
    ring_nf at h ⊢
    linarith

theorem c_classical_branch_rationalized (g q : ℝ) (hg : g ≠ 0)
    (hd : 0 ≤ 1-4*g*q) :
    (1-Real.sqrt (1-4*g*q))/(2*g)=2*q/(1+Real.sqrt (1-4*g*q)) := by
  have hs := Real.sq_sqrt hd
  have hn : 1+Real.sqrt (1-4*g*q) ≠ 0 := by positivity
  apply (div_eq_div_iff (mul_ne_zero (by norm_num) hg) hn).2
  nlinarith

end QBIR55
#print axioms QBIR55.integral_constant_bound
#print axioms QBIR55.integral_finite_bound
#print axioms QBIR55.integral_two_regions
#print axioms QBIR55.integral_shell_sum
#print axioms QBIR55.summable_shell_majorant
#print axioms QBIR55.weighted_sequence_bound
#print axioms QBIR55.c_geometry_kinematic_identity
#print axioms QBIR55.c_conformal_stress_trace
#print axioms QBIR55.c_conformal_conservation
#print axioms QBIR55.c_friedmann_reduction
#print axioms QBIR55.c_classical_branch_rationalized

namespace QBIR56
open Set MeasureTheory Filter Topology
open scoped BigOperators
theorem dyadic_cover (R r : ℝ) (hR : 0<R) (hr : R≤ r) :
    ∃ j : ℕ, r∈Icc (R*2^j) (2*(R*2^j)) := by
  have hpow (j : ℕ) : 1≤ (2:ℝ)^j := by
    induction j with
    | zero => norm_num
    | succ j ih => rw [pow_succ]; linarith
  have hnat (j : ℕ) : (j:ℝ)≤ (2:ℝ)^j := by
    induction j with
    | zero => norm_num
    | succ j ih => rw [Nat.cast_succ,pow_succ]; linarith [hpow j]
  obtain ⟨m,hm⟩ := exists_nat_gt (r/R)
  have hm' : r≤ 2*(R*2^m) := by
    have h1 := (div_lt_iff₀ hR).1 hm
    have h2 := mul_le_mul_of_nonneg_right (hnat m) hR.le
    have h3 : 0≤ R*2^m := by positivity
    nlinarith
  have hc (m : ℕ) : ∀ u : ℝ, R≤ u → u≤ 2*(R*2^m) →
      ∃ j : ℕ, u∈Icc (R*2^j) (2*(R*2^j)) := by
    induction m with
    | zero =>
      intro u hl hu
      exact ⟨0,by simpa only [pow_zero,mul_one] using (show u∈Icc R (2*R) from ⟨hl,by simpa only [pow_zero,mul_one] using hu⟩)⟩
    | succ m ih =>
      intro u hl hu
      by_cases h : u≤ 2*(R*2^m)
      · exact ih u hl h
      · refine ⟨m+1,?_,hu⟩
        rw [pow_succ]
        linarith [lt_of_not_ge h]
  exact hc m r hr hm'

-- Exact inverse-square geometric majorant. The finite extended sum follows
-- from a real summable series, avoiding division by infinity.
theorem dyadic_summable (R C : ℝ) (hR : 0<R) :
    Summable (fun j : ℕ => C*((R*2^j)⁻¹)^2) := by
  have hs := (summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤ 1/4)
    (by norm_num : (1/4:ℝ)<1)).mul_left (C*(R⁻¹)^2)
  have he : (fun j : ℕ => C*((R*2^j)⁻¹)^2) = fun j => (C*(R⁻¹)^2)*(1/4:ℝ)^j := by
    funext j
    have h2 : (2:ℝ)^j≠0 := pow_ne_zero _ (by norm_num)
    have h1 : ((R*2^j)⁻¹)^2=(R⁻¹)^2*(((2:ℝ)^j)⁻¹)^2 := by
      field_simp [ne_of_gt hR,h2]
    have h3 : (((2:ℝ)^j)⁻¹)^2=(1/4:ℝ)^j := by
      rw [← inv_pow, pow_right_comm]
      norm_num
    rw [h1,h3]
    ring
  rw [he]
  exact hs


theorem c_collision_obstructs_finite_derivative (g C a da dx x : ℝ)
    (hC : C ≠ 0) (ha : a ≠ 0) (hda : da ≠ 0)
    (hc : 1-2*g*x=0)
    (hd : (1-2*g*x)*dx = -4*C*da/a^5) : False := by
  rw [hc, zero_mul] at hd
  have hz : -4*C*da=0 := (div_eq_zero_iff.mp hd.symm).resolve_right (pow_ne_zero 5 ha)
  exact (mul_ne_zero (mul_ne_zero (by norm_num) hC) hda) hz

theorem c_acceleration_from_response (g C a H x y : ℝ)
    (ha : a ≠ 0) (hH : H ≠ 0)
    (h : (1-2*g*x)*(2*H*(y-x)) = -4*C*(H*a)/a^5) :
    (1-2*g*x)*(y-x) = -2*C/a^4 := by
  have hq : -4*C*(H*a)/a^5=2*H*(-2*C/a^4) := by
    field_simp [ha]
    ring
  rw [hq] at h
  have hz : (2*H)*((1-2*g*x)*(y-x)-(-2*C/a^4))=0 := by
    linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left
    (mul_ne_zero (by norm_num) hH))

section
variable {G : Type*} [AddCommGroup G]
def translate (a : G) (f : G → ℂ) : G → ℂ := fun m => f (m+a)
def delta (a : G) (f : G → ℂ) : G → ℂ := fun m => translate a f m-f m
def iterDelta (a : G) : ℕ → (G → ℂ) → (G → ℂ)
  | 0, f => f
  | n+1, f => delta a (iterDelta a n f)

theorem translate_zero (f : G → ℂ) : translate 0 f=f := by funext m; simp [translate]
theorem translate_add (a b : G) (f : G → ℂ) : translate a (translate b f)=translate (a+b) f := by
  funext m; simp [translate,add_assoc]
theorem translate_summable (a : G) (f : G → ℂ) (hf : Summable f) : Summable (translate a f) := by
  exact (Equiv.addRight a).summable_iff.mpr hf

theorem translate_tsum (a : G) (f : G → ℂ) : (∑' m, translate a f m) = ∑' m, f m :=
  (Equiv.addRight a).tsum_eq f

theorem delta_zero (f : G → ℂ) : delta 0 f=0 := by funext m; simp [delta,translate]
theorem delta_add (a : G) (f g : G → ℂ) : delta a (f+g)=delta a f+delta a g := by
  funext m; simp only [delta,translate,Pi.add_apply]; ring

theorem delta_sub (a : G) (f g : G → ℂ) : delta a (f-g)=delta a f-delta a g := by
  funext m; simp only [delta,translate,Pi.sub_apply]; ring

theorem delta_mul (a : G) (f g : G → ℂ) (m : G) :
    delta a (fun x => f x*g x) m = delta a f m*translate a g m+f m*delta a g m := by
  simp only [delta,translate]; ring

theorem delta_commute (a b : G) (f : G → ℂ) : delta a (delta b f)=delta b (delta a f) := by
  funext m; simp only [delta,translate]; rw [show m+a+b=m+b+a by abel]; ring

theorem delta_summable (a : G) (f : G → ℂ) (hf : Summable f) : Summable (delta a f) :=
  (translate_summable a f hf).sub hf

theorem delta_tsum_zero (a : G) (f : G → ℂ) (hf : Summable f) : (∑' m, delta a f m)=0 := by
  unfold delta
  rw [(translate_summable a f hf).tsum_sub hf,translate_tsum,sub_self]

theorem iter_summable (a : G) (f : G → ℂ) (hf : Summable f) (n : ℕ) : Summable (iterDelta a n f) := by
  induction n with
  | zero => exact hf
  | succ n ih => exact delta_summable a _ ih

theorem iter_tsum_zero (a : G) (f : G → ℂ) (hf : Summable f) (n : ℕ) : (∑' m, iterDelta a (n+1) f m)=0 :=
  delta_tsum_zero a _ (iter_summable a f hf n)

theorem norm_summable_mul_bounded {ι : Type*} (f g : ι → ℂ) (hf : Summable (fun m => ‖f m‖))
    (B : ℝ) (_hB : 0 ≤ B) (hg : ∀ m, ‖g m‖ ≤ B) : Summable (fun m => ‖f m*g m‖) := by
  apply (hf.mul_right B).of_nonneg_of_le (fun m => norm_nonneg _)
  intro m
  exact (norm_mul _ _).le.trans (mul_le_mul_of_nonneg_left (hg m) (norm_nonneg _))

theorem norm_summable_translate (a : G) (f : G → ℂ) (hf : Summable (fun m => ‖f m‖)) :
    Summable (fun m => ‖f (m+a)‖) := (Equiv.addRight a).summable_iff.mpr hf


end
end QBIR56
#print axioms QBIR56.dyadic_cover
#print axioms QBIR56.dyadic_summable
#print axioms QBIR56.c_collision_obstructs_finite_derivative
#print axioms QBIR56.c_acceleration_from_response
#print axioms QBIR56.translate_zero
#print axioms QBIR56.translate_add
#print axioms QBIR56.translate_summable
#print axioms QBIR56.translate_tsum
#print axioms QBIR56.delta_zero
#print axioms QBIR56.delta_add
#print axioms QBIR56.delta_sub
#print axioms QBIR56.delta_mul
#print axioms QBIR56.delta_commute
#print axioms QBIR56.delta_summable
#print axioms QBIR56.delta_tsum_zero
#print axioms QBIR56.iter_summable
#print axioms QBIR56.iter_tsum_zero
#print axioms QBIR56.norm_summable_mul_bounded
#print axioms QBIR56.norm_summable_translate


namespace QBIR57
open Set

/- Scalar analogue of the FHT mode-energy cancellation. A,B,C are the
   position variance, mixed covariance and momentum variance. -/
theorem covariance_determinant (A B C D : ℝ) :
    (2*B)*C+A*(-2*D*B)-2*B*(C-D*A)=0 := by ring

/-- The WKB trial covariance has the canonical pure-state determinant. -/
theorem trial_determinant (W U : ℝ) (hW : W ≠ 0) :
    (1/(2*W))*(W/2+U^2/(8*W^3))-(-U/(4*W^2))^2=1/4 := by
  field_simp [hW]
  ring

/-- The mixed covariance defect is precisely the WKB residual times A. -/
theorem trial_mixed_defect (D W U V : ℝ) (hW : W ≠ 0) :
    -V/(4*W^2)+U^2/(2*W^3)-(W/2+U^2/(8*W^3))+D/(2*W) =
      (D-W^2-V/(2*W)+3*U^2/(4*W^2))/(2*W) := by
  field_simp [hW]
  ring

/-- The momentum covariance defect contains the same residual. -/
theorem trial_momentum_defect (D W U V : ℝ) (hW : W ≠ 0) :
    U/2+U*V/(4*W^3)-3*U^3/(8*W^4)+2*D*(-U/(4*W^2)) =
      -U/(2*W^2)*(D-W^2-V/(2*W)+3*U^2/(4*W^2)) := by
  field_simp [hW]
  ring

/-- The stiff frequency terms cancel in the covariance error energy. -/
theorem covariance_energy_derivative (D X Y Z : ℝ → ℝ) (t d F G : ℝ)
    (hd : HasDerivAt D d t) (hx : HasDerivAt X (2*Y t) t)
    (hy : HasDerivAt Y (Z t-D t*X t+F) t)
    (hz : HasDerivAt Z (-2*D t*Y t+G) t) :
    HasDerivAt (fun s => D s^2*X s^2+2*D s*Y s^2+Z s^2)
      (2*D t*d*X t^2+2*d*Y t^2+4*D t*Y t*F+2*Z t*G) t := by
  have h := (((hd.pow 2).mul (hx.pow 2)).add
    ((hd.const_mul 2).mul (hy.pow 2))).add (hz.pow 2)
  convert h using 1
  simp [Pi.pow_apply]
  ring

/-- A frequency-independent energy inequality for the subtracted covariance. -/
theorem covariance_energy_bound (D d X Y Z F G M : ℝ)
    (hD : 0 ≤ D) (hM : 0 ≤ M) (hd : d ≤ M*D) :
    2*D*d*X^2+2*d*Y^2+4*D*Y*F+2*Z*G ≤
      (2*M+1)*(D^2*X^2+2*D*Y^2+Z^2)+2*D*F^2+G^2 := by
  have h1 := mul_le_mul_of_nonneg_right hd (show 0 ≤ 2*D*X^2 by positivity)
  have h2 := mul_le_mul_of_nonneg_right hd (show 0 ≤ 2*Y^2 by positivity)
  have h3 := mul_nonneg (show 0 ≤ 2*D by positivity) (sq_nonneg (Y-F))
  have h4 := sq_nonneg (Z-G)
  have h5 := mul_nonneg hM (sq_nonneg Z)
  have h6 := mul_nonneg hM (mul_nonneg hD (sq_nonneg Y))
  have h7 := mul_nonneg (sq_nonneg D) (sq_nonneg X)
  nlinarith only [h1,h2,h3,h4,h5,h6,h7]

/-- Extract the position-variance error with two powers of frequency gained
    in the squared energy. -/
theorem covariance_position_gain (k D X Y Z E : ℝ)
    (hk : 0 < k) (hd : k^2 ≤ D)
    (he : D^2*X^2+2*D*Y^2+Z^2 ≤ E) : X^2 ≤ E/k^4 := by
  have hD : 0 ≤ D := (sq_nonneg k).trans hd
  have h1 : k^4 ≤ D^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hd) (add_nonneg hD (sq_nonneg k))]
  apply (le_div_iff₀ (pow_pos hk 4)).2
  have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg X)
  nlinarith [mul_nonneg hD (sq_nonneg Y), sq_nonneg Z]

end QBIR57
#print axioms QBIR57.covariance_determinant
#print axioms QBIR57.trial_determinant
#print axioms QBIR57.trial_mixed_defect
#print axioms QBIR57.trial_momentum_defect
#print axioms QBIR57.covariance_energy_derivative
#print axioms QBIR57.covariance_energy_bound
#print axioms QBIR57.covariance_position_gain

namespace QBIR58
open Set

/-- The covariance forcing is controlled by the WKB residual itself. -/
theorem residual_forcing (D W U R : ℝ) (hW : W ≠ 0)
    (h : D/(2*W^2)+U^2/(4*W^4) ≤ (2:ℝ)) :
    2*D*(R/(2*W))^2+(-U/(2*W^2)*R)^2 ≤ 2*R^2 := by
  have he : 2*D*(R/(2*W))^2+(-U/(2*W^2)*R)^2 =
      (D/(2*W^2)+U^2/(4*W^4))*R^2 := by
    field_simp [hW]
    ring
  rw [he]
  exact mul_le_mul_of_nonneg_right h (sq_nonneg R)

/-- Integrate the actual covariance error system, with uniform residual forcing. -/
theorem covariance_integrated (D X Y Z d F G : ℝ → ℝ) (M B t : ℝ)
    (hM : 0 ≤ M) (hB : 0 ≤ B) (ht : 0 ≤ t)
    (hd : ∀ s, HasDerivAt D (d s) s)
    (hx : ∀ s, HasDerivAt X (2*Y s) s)
    (hy : ∀ s, HasDerivAt Y (Z s-D s*X s+F s) s)
    (hz : ∀ s, HasDerivAt Z (-2*D s*Y s+G s) s)
    (hp : ∀ s ∈ Icc 0 t, 0 ≤ D s)
    (hm : ∀ s ∈ Icc 0 t, d s ≤ M*D s)
    (hb : ∀ s ∈ Icc 0 t, 2*D s*(F s)^2+(G s)^2 ≤ B) :
    D t^2*X t^2+2*D t*Y t^2+Z t^2 ≤ Real.exp ((2*M+1)*t)*
      (D 0^2*X 0^2+2*D 0*Y 0^2+Z 0^2+B*t) := by
  apply QBIR43.integrated_gap
    (fun s => D s^2*X s^2+2*D s*Y s^2+Z s^2)
    (fun s => 2*D s*d s*X s^2+2*d s*Y s^2+4*D s*Y s*F s+2*Z s*G s)
    (2*M+1) B t (by linarith) hB ht
  · intro s
    exact QBIR57.covariance_energy_derivative D X Y Z s (d s) (F s) (G s)
      (hd s) (hx s) (hy s) (hz s)
  · intro s hs
    have h := QBIR57.covariance_energy_bound (D s) (d s) (X s) (Y s) (Z s)
      (F s) (G s) M (hp s hs) hM (hm s hs)
    linarith [hb s hs]

/-- A fourth-order residual yields a sixth-order position error, provided
    the initial covariance error energy has eighth-order decay. -/
theorem position_sixth (k D X Y Z A : ℝ) (hk : 0 < k) (hA : 0 ≤ A)
    (hd : k^2 ≤ D) (he : D^2*X^2+2*D*Y^2+Z^2 ≤ A^2/k^8) :
    |X| ≤ A/k^6 := by
  have h := QBIR57.covariance_position_gain k D X Y Z (A^2/k^8) hk hd he
  have hh : A^2/k^8/k^4 = (A/k^6)^2 := by
    field_simp [ne_of_gt hk]
  rw [hh] at h
  have hn : 0 ≤ A/k^6 := by positivity
  by_contra! hc
  have hp := mul_pos (sub_pos.mpr hc) (show 0 < |X|+A/k^6 by linarith [abs_nonneg X])
  nlinarith [sq_abs X]

/-- The radial position-error integrand retains fourth-order decay. -/
theorem radial_position (k X A : ℝ) (hk : 0 < k) (h : |X| ≤ A/k^6) :
    |k^2*X| ≤ A/k^4 := by
  rw [abs_mul, abs_of_nonneg (sq_nonneg k)]
  calc
    k^2*|X| ≤ k^2*(A/k^6) := mul_le_mul_of_nonneg_left h (sq_nonneg k)
    _ = A/k^4 := by field_simp [ne_of_gt hk]

end QBIR58
#print axioms QBIR58.residual_forcing
#print axioms QBIR58.covariance_integrated
#print axioms QBIR58.position_sixth
#print axioms QBIR58.radial_position

namespace QBIR59
open Set

/-- Subtract two residual covariance systems without losing the stiff cancellation. -/
theorem difference_system (D H X Y Z U V W dF dG : ℝ) :
    (Z-D*X)-(W-H*U)+dF = (Z-W)-D*(X-U)+(dF-(D-H)*U) ∧
    -2*D*Y-(-2*H*V)+dG = -2*D*(Y-V)+(dG-2*(D-H)*V) := by
  constructor <;> ring

/-- The new forcing consists of residual variation and background variation. -/
theorem difference_forcing (D L U V F G : ℝ) (hD : 0 ≤ D) :
    2*D*(F-L*U)^2+(G-2*L*V)^2 ≤
      4*D*F^2+2*G^2+4*D*L^2*U^2+8*L^2*V^2 := by
  have h1 := mul_nonneg (show 0 ≤ 2*D by positivity) (sq_nonneg (F+L*U))
  have h2 := sq_nonneg (G+2*L*V)
  nlinarith only [h1,h2]

/-- The geometric forcing is bounded by the reference error energy,
    with an additional inverse frequency-squared gain. -/
theorem geometric_forcing (D H L U V W E : ℝ) (_hD : 0 ≤ D)
    (hH : 0 < H) (hc : D ≤ 2*H)
    (he : H^2*U^2+2*H*V^2+W^2 ≤ E) :
    4*D*L^2*U^2+8*L^2*V^2 ≤ 8*L^2*E/H := by
  apply (le_div_iff₀ hH).2
  have h1 := mul_le_mul_of_nonneg_right hc (show 0 ≤ 4*H*L^2*U^2 by positivity)
  have h2 := mul_le_mul_of_nonneg_left he (show 0 ≤ 8*L^2 by positivity)
  have h3 : 0 ≤ 8*L^2*H*V^2 := by positivity
  have h4 : 0 ≤ 8*L^2*W^2 := by positivity
  nlinarith only [h1,h2,h3,h4]

/-- Integrate the difference system on a common time interval. -/
theorem integrated_difference (D H X Y Z U V W d F G P Q : ℝ → ℝ)
    (M B t : ℝ) (hM : 0 ≤ M) (hB : 0 ≤ B) (ht : 0 ≤ t)
    (hd : ∀ s, HasDerivAt D (d s) s)
    (hx : ∀ s, HasDerivAt X (2*Y s) s)
    (hy : ∀ s, HasDerivAt Y (Z s-D s*X s+F s) s)
    (hz : ∀ s, HasDerivAt Z (-2*D s*Y s+G s) s)
    (hu : ∀ s, HasDerivAt U (2*V s) s)
    (hv : ∀ s, HasDerivAt V (W s-H s*U s+P s) s)
    (hw : ∀ s, HasDerivAt W (-2*H s*V s+Q s) s)
    (hp : ∀ s ∈ Icc 0 t, 0 ≤ D s)
    (hm : ∀ s ∈ Icc 0 t, d s ≤ M*D s)
    (hb : ∀ s ∈ Icc 0 t, 2*D s*(F s-P s-(D s-H s)*U s)^2+
      (G s-Q s-2*(D s-H s)*V s)^2 ≤ B) :
    D t^2*(X t-U t)^2+2*D t*(Y t-V t)^2+(Z t-W t)^2 ≤
      Real.exp ((2*M+1)*t)*(D 0^2*(X 0-U 0)^2+2*D 0*(Y 0-V 0)^2+
        (Z 0-W 0)^2+B*t) := by
  apply QBIR58.covariance_integrated D (fun s => X s-U s) (fun s => Y s-V s)
    (fun s => Z s-W s) d (fun s => F s-P s-(D s-H s)*U s)
    (fun s => G s-Q s-2*(D s-H s)*V s) M B t hM hB ht hd
  · intro s
    convert (hx s).sub (hu s) using 1 ; ring
  · intro s
    convert (hy s).sub (hv s) using 1 ; ring
  · intro s
    convert (hz s).sub (hw s) using 1 ; ring
  · exact hp
  · exact hm
  · exact hb

/-- The integrated difference energy yields a radial Lipschitz majorant. -/
theorem radial_difference (k D X Y Z A δ : ℝ) (hk : 0 < k)
    (hA : 0 ≤ A) (hδ : 0 ≤ δ)
    (hd : k^2 ≤ D) (he : D^2*X^2+2*D*Y^2+Z^2 ≤ (A*δ)^2/k^8) :
    |k^2*X| ≤ A*δ/k^4 :=
  QBIR58.radial_position k X (A*δ) hk
    (QBIR58.position_sixth k D X Y Z (A*δ) hk (mul_nonneg hA hδ) hd he)

end QBIR59
#print axioms QBIR59.difference_system
#print axioms QBIR59.difference_forcing
#print axioms QBIR59.geometric_forcing
#print axioms QBIR59.integrated_difference
#print axioms QBIR59.radial_difference

namespace QBIR60
open QBIR48

/-- Frequency-normalized correction jets, using the existing FHT paired bounds. -/
def paired (δ x y : ℝ) : Prop := ∃ K : ℝ, Pr K δ x y

theorem paired_add {δ x y u v : ℝ} (h : paired δ x y) (g : paired δ u v) :
    paired δ (x+u) (y+v) := by
  obtain ⟨K,hK⟩ := h
  obtain ⟨L,hL⟩ := g
  exact ⟨K+L, pr_add hK hL⟩

theorem paired_sub {δ x y u v : ℝ} (h : paired δ x y) (g : paired δ u v) :
    paired δ (x-u) (y-v) := by
  obtain ⟨K,hK⟩ := h
  obtain ⟨L,hL⟩ := g
  exact ⟨K+L, pr_sub hK hL⟩

theorem paired_mul {δ x y u v : ℝ} (hd : 0 ≤ δ) (h : paired δ x y) (g : paired δ u v) :
    paired δ (x*u) (y*v) := by
  obtain ⟨K,hK⟩ := h
  obtain ⟨L,hL⟩ := g
  exact ⟨2*(K*L), pr_mul hd hK hL⟩

/-- Exact fourth-order factorization of the corrected WKB residual.
    c,e are normalized first and second correction jets; f is the
    uncorrected second jet. The normalized zeroth correction is z. -/
theorem residual_factor (k D B a b z c e : ℝ) (hk : k ≠ 0)
    (hD : D ≠ 0) (hB : B ≠ 0) (h : B=D+z/k^2) :
    k^4*(QBIR35.correction B (a+c/k^2) (b+e/k^2)-QBIR35.correction D a b) =
      (1/4)*(-e*(k^2/B)+(1/k^2)*z*b*(k^2/B)*(k^2/D))+
      (5/16)*((a+c/k^2)^2*(k^2/B)^2-a^2*(k^2/D)^2) := by
  have hz : B-D=z/k^2 := by linarith
  have hq : 1/D-1/B=z/(k^2*B*D) := by
    rw [QBIR35.reciprocal_difference D B hD hB, hz]
    field_simp [hk,hD,hB]
  have hs : -(b+e/k^2)/(4*B)+b/(4*D) =
      -e/(4*k^2*B)+b/4*(1/D-1/B) := by
    field_simp [hk,hD,hB]
    ring
  unfold QBIR35.correction
  rw [show -(b+e/k^2)/(4*B)+5*(a+c/k^2)^2/(16*B^2)-
      (-b/(4*D)+5*a^2/(16*D^2)) =
      (-(b+e/k^2)/(4*B)+b/(4*D))+
        (5*(a+c/k^2)^2/(16*B^2)-5*a^2/(16*D^2)) by ring, hs, hq]
  field_simp [hk,hD,hB]

/-- Uniform paired bound for the explicit normalized residual polynomial.
    All constants are independent of the frequency. -/
theorem residual_polynomial {δ K r r' a a' z z' c c' e e' b b' u u' v v' : ℝ}
    (hd : 0 ≤ δ) (hr : Pr K δ r r') (ha : Pr K δ a a')
    (hz : Pr K δ z z') (hc : Pr K δ c c') (he : Pr K δ e e')
    (hb : Pr K δ b b') (hu : Pr K δ u u') (hv : Pr K δ v v') :
    Pr ((1/4)*(2*(K*K)+2*(2*(2*(2*(K*K)*K)*K)*K)) +
      (5/16)*(2*(2*((K+2*(K*K))*(K+2*(K*K)))*(2*(K*K)))+2*(2*(K*K)*(2*(K*K))))) δ
      ((1/4)*(-e*u+r*z*b*u*v)+(5/16)*((a+r*c)^2*u^2-a^2*v^2))
      ((1/4)*(-e'*u'+r'*z'*b'*u'*v')+(5/16)*((a'+r'*c')^2*u'^2-a'^2*v'^2)) := by
  have h1 := pr_mul hd (pr_neg he) hu
  have h2 := pr_mul hd (pr_mul hd (pr_mul hd (pr_mul hd hr hz) hb) hu) hv
  have h3 := pr_scale (pr_add h1 h2) (show |(1/4:ℝ)| ≤ 1/4 by norm_num)
  have h4 := pr_add ha (pr_mul hd hr hc)
  have h5 := pr_mul hd (pr_mul hd h4 h4) (pr_mul hd hu hu)
  have h6 := pr_mul hd (pr_mul hd ha ha) (pr_mul hd hv hv)
  have h7 := pr_scale (pr_sub h5 h6) (show |(5/16:ℝ)| ≤ 5/16 by norm_num)
  simpa only [pow_two] using pr_add h3 h7

/-- Extract the frequency-decaying Lipschitz bound from a normalized pair. -/
theorem unnormalize {k L δ x y : ℝ} (hk : 0 < k)
    (h : Pr L δ (k^4*x) (k^4*y)) : |x-y| ≤ L*δ/k^4 := by
  apply (le_div_iff₀ (pow_pos hk 4)).2
  have hh := h.2.2
  rw [← mul_sub, abs_mul, abs_of_pos (pow_pos hk 4)] at hh
  simpa only [mul_comm] using hh

end QBIR60
#print axioms QBIR60.paired_add
#print axioms QBIR60.paired_sub
#print axioms QBIR60.paired_mul
#print axioms QBIR60.residual_factor
#print axioms QBIR60.residual_polynomial
#print axioms QBIR60.unnormalize

namespace QBIR61
open QBIR48 QBIR60

/-- Paired bounds are stable under multiplication by a fixed scalar. -/
theorem paired_scale {δ x y : ℝ} (s : ℝ) (h : paired δ x y) :
    paired δ (s*x) (s*y) := by
  obtain ⟨K,hK⟩ := h
  exact ⟨|s| * K, pr_scale hK (le_refl |s|)⟩

theorem paired_const {δ : ℝ} (hd : 0 ≤ δ) (x : ℝ) : paired δ x x :=
  ⟨|x|, pr_const hd x⟩

theorem paired_inv {δ x y b : ℝ} (hd : 0 ≤ δ) (hb : 0 < b)
    (hx : b ≤ x) (hy : b ≤ y) (h : paired δ x y) : paired δ x⁻¹ y⁻¹ := by
  obtain ⟨K,hK⟩ := h
  exact ⟨_, pr_inv hd hb hx hy hK⟩

/-- Normalized inverse frequency, with an explicit common bound independent of k. -/
theorem normalized_inverse (k D H L δ : ℝ) (hk : 1 ≤ k)
    (hD : k^2/2 ≤ D) (hH : k^2/2 ≤ H) (hL : 0 ≤ L) (hδ : 0 ≤ δ)
    (hg : |D-H| ≤ L*δ) : Pr (2+4*L) δ (k^2/D) (k^2/H) := by
  have hk2 : 1 ≤ k^2 := one_le_pow₀ hk
  have d : 0 < D := by linarith
  have h : 0 < H := by linarith
  have u : 0 ≤ k^2/D := by positivity
  have v : 0 ≤ k^2/H := by positivity
  have hu : k^2/D ≤ 2 := (div_le_iff₀ d).2 (by linarith)
  have hv : k^2/H ≤ 2 := (div_le_iff₀ h).2 (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_of_nonneg u]; linarith
  · rw [abs_of_nonneg v]; linarith
  have he : k^2/D-k^2/H = -(k^2/D)*(k^2/H)*((D-H)/k^2) := by
    field_simp [d.ne',h.ne',show k ≠ 0 by linarith]; ring
  rw [he,abs_mul,abs_mul,abs_neg,abs_of_nonneg u,abs_of_nonneg v,abs_div,
    abs_of_nonneg (sq_nonneg k)]
  have hg' : |D-H|/k^2 ≤ L*δ := by
    apply (div_le_iff₀ (by positivity : 0 < k^2)).2
    exact hg.trans (le_mul_of_one_le_right (mul_nonneg hL hδ) hk2)
  have hm := mul_le_mul hu hv v (by norm_num : (0:ℝ) ≤ 2)
  have hh := mul_le_mul hm hg' (by positivity : 0 ≤ |D-H|/k^2)
    (by norm_num : (0:ℝ) ≤ 2*2)
  nlinarith only [hh,hδ]

/-- Normalized zeroth correction is a polynomial in bounded jets and inverse frequency. -/
theorem normalized_correction (k D a b : ℝ) (hk : k ≠ 0) (hD : D ≠ 0) :
    k^2*QBIR35.correction D a b =
      (-1/4)*b*(k^2/D)+(5/16)*a^2*(k^2/D)^2*(1/k^2) := by
  unfold QBIR35.correction
  field_simp [hk,hD]

/-- Normalized first correction jet. -/
theorem normalized_first (k D a b c : ℝ) (hk : k ≠ 0) (hD : D ≠ 0) :
    k^2*QBIR37Jets.jetFirst D a b c =
      (-1/4)*c*(k^2/D)+(7/8)*a*b*(k^2/D)^2*(1/k^2)-
      (5/8)*a^3*(k^2/D)^3*(1/k^2)^2 := by
  unfold QBIR37Jets.jetFirst
  field_simp [hk,hD]

end QBIR61
#print axioms QBIR61.paired_scale
#print axioms QBIR61.paired_const
#print axioms QBIR61.paired_inv
#print axioms QBIR61.normalized_inverse
#print axioms QBIR61.normalized_correction
#print axioms QBIR61.normalized_first

namespace QBIR62
open QBIR48 QBIR60 QBIR61

theorem paired_square {δ x y : ℝ} (hd : 0 ≤ δ) (h : paired δ x y) : paired δ (x^2) (y^2) := by
  simpa only [pow_two] using paired_mul hd h h

theorem paired_cube {δ x y : ℝ} (hd : 0 ≤ δ) (h : paired δ x y) : paired δ (x^3) (y^3) := by
  simpa only [pow_succ, pow_one] using paired_mul hd (paired_square hd h) h

theorem paired_fourth {δ x y : ℝ} (hd : 0 ≤ δ) (h : paired δ x y) : paired δ (x^4) (y^4) := by
  have e (z : ℝ) : (z^2)^2 = z^4 := by ring
  simpa only [e] using paired_square hd (paired_square hd h)

theorem normalized_second (k D a b c d : ℝ) (hk : k ≠ 0) (hD : D ≠ 0) :
    k^2*QBIR37Jets.second D a b c d =
      (-1/4)*d*(k^2/D)+(9/8*a*c+7/8*b^2)*(k^2/D)^2*(1/k^2)-
      (29/8)*a^2*b*(k^2/D)^3*(1/k^2)^2+(15/8)*a^4*(k^2/D)^4*(1/k^2)^3 := by
  unfold QBIR37Jets.second
  field_simp [hk,hD]

theorem correction_pair {δ a a' b b' u u' r r' : ℝ} (hd : 0 ≤ δ)
    (ha : paired δ a a') (hb : paired δ b b') (hu : paired δ u u') (hr : paired δ r r') :
    paired δ ((-1/4)*b*u+(5/16)*a^2*u^2*r) ((-1/4)*b'*u'+(5/16)*a'^2*u'^2*r') :=
  paired_add (paired_mul hd (paired_scale (-1/4) hb) hu)
    (paired_mul hd (paired_mul hd (paired_scale (5/16) (paired_square hd ha)) (paired_square hd hu)) hr)

theorem first_pair {δ a a' b b' c c' u u' r r' : ℝ} (hd : 0 ≤ δ)
    (ha : paired δ a a') (hb : paired δ b b') (hc : paired δ c c') (hu : paired δ u u') (hr : paired δ r r') :
    paired δ ((-1/4)*c*u+(7/8)*a*b*u^2*r-(5/8)*a^3*u^3*r^2)
      ((-1/4)*c'*u'+(7/8)*a'*b'*u'^2*r'-(5/8)*a'^3*u'^3*r'^2) :=
  paired_sub (paired_add (paired_mul hd (paired_scale (-1/4) hc) hu)
    (paired_mul hd (paired_mul hd (paired_mul hd (paired_scale (7/8) ha) hb) (paired_square hd hu)) hr))
    (paired_mul hd (paired_mul hd (paired_scale (5/8) (paired_cube hd ha)) (paired_cube hd hu)) (paired_square hd hr))

theorem second_pair {δ a a' b b' c c' d d' u u' r r' : ℝ} (hd : 0 ≤ δ)
    (ha : paired δ a a') (hb : paired δ b b') (hc : paired δ c c') (he : paired δ d d')
    (hu : paired δ u u') (hr : paired δ r r') :
    paired δ ((-1/4)*d*u+(9/8*a*c+7/8*b^2)*u^2*r-(29/8)*a^2*b*u^3*r^2+(15/8)*a^4*u^4*r^3)
      ((-1/4)*d'*u'+(9/8*a'*c'+7/8*b'^2)*u'^2*r'-(29/8)*a'^2*b'*u'^3*r'^2+(15/8)*a'^4*u'^4*r'^3) :=
  paired_add (paired_sub (paired_add (paired_mul hd (paired_scale (-1/4) he) hu)
    (paired_mul hd (paired_mul hd (paired_add (paired_mul hd (paired_scale (9/8) ha) hc)
      (paired_scale (7/8) (paired_square hd hb))) (paired_square hd hu)) hr))
    (paired_mul hd (paired_mul hd (paired_mul hd (paired_scale (29/8) (paired_square hd ha)) hb)
      (paired_cube hd hu)) (paired_square hd hr)))
    (paired_mul hd (paired_mul hd (paired_scale (15/8) (paired_fourth hd ha)) (paired_fourth hd hu)) (paired_cube hd hr))

theorem paired_neg {δ x y : ℝ} (h : paired δ x y) : paired δ (-x) (-y) := by
  obtain ⟨K,hK⟩ := h
  exact ⟨K,pr_neg hK⟩

theorem residual_pair {δ r r' a a' z z' c c' e e' b b' u u' v v' : ℝ}
    (hd : 0 ≤ δ) (hr : paired δ r r') (ha : paired δ a a') (hz : paired δ z z')
    (hc : paired δ c c') (he : paired δ e e') (hb : paired δ b b')
    (hu : paired δ u u') (hv : paired δ v v') :
    paired δ ((1/4)*(-e*u+r*z*b*u*v)+(5/16)*((a+r*c)^2*u^2-a^2*v^2))
      ((1/4)*(-e'*u'+r'*z'*b'*u'*v')+(5/16)*((a'+r'*c')^2*u'^2-a'^2*v'^2)) :=
  paired_add (paired_scale (1/4) (paired_add (paired_mul hd (paired_neg he) hu)
    (paired_mul hd (paired_mul hd (paired_mul hd (paired_mul hd hr hz) hb) hu) hv)))
    (paired_scale (5/16) (paired_sub (paired_mul hd (paired_square hd (paired_add ha (paired_mul hd hr hc))) (paired_square hd hu))
      (paired_mul hd (paired_square hd ha) (paired_square hd hv))))

theorem residual_extract {k δ x y : ℝ} (hk : 0 < k) (h : paired δ (k^4*x) (k^4*y)) :
    ∃ L : ℝ, 0 ≤ L ∧ |x-y| ≤ L*δ/k^4 := by
  obtain ⟨L,hL⟩ := h
  exact ⟨L,pr_nonneg hL,unnormalize hk hL⟩

end QBIR62
#print axioms QBIR62.paired_square
#print axioms QBIR62.paired_cube
#print axioms QBIR62.paired_fourth
#print axioms QBIR62.normalized_second
#print axioms QBIR62.correction_pair
#print axioms QBIR62.first_pair
#print axioms QBIR62.second_pair
#print axioms QBIR62.paired_neg
#print axioms QBIR62.residual_pair
#print axioms QBIR62.residual_extract

namespace QBIR63
open QBIR48 QBIR60 QBIR61 QBIR62

/-- Unlike pointwise paired bounds, this requires a single constant for all indices. -/
def UniformPair {ι : Type*} (δ : ℝ) (f g : ι → ℝ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ i, Pr K δ (f i) (g i)

theorem uniform_add {ι : Type*} {δ : ℝ} {f g u v : ι → ℝ}
    (h : UniformPair δ f g) (j : UniformPair δ u v) :
    UniformPair δ (fun i => f i+u i) (fun i => g i+v i) := by
  obtain ⟨K,hK,h⟩ := h
  obtain ⟨L,hL,j⟩ := j
  exact ⟨K+L,add_nonneg hK hL,fun i => pr_add (h i) (j i)⟩

theorem uniform_sub {ι : Type*} {δ : ℝ} {f g u v : ι → ℝ}
    (h : UniformPair δ f g) (j : UniformPair δ u v) :
    UniformPair δ (fun i => f i-u i) (fun i => g i-v i) := by
  obtain ⟨K,hK,h⟩ := h
  obtain ⟨L,hL,j⟩ := j
  exact ⟨K+L,add_nonneg hK hL,fun i => pr_sub (h i) (j i)⟩

theorem uniform_mul {ι : Type*} {δ : ℝ} {f g u v : ι → ℝ} (hd : 0 ≤ δ)
    (h : UniformPair δ f g) (j : UniformPair δ u v) :
    UniformPair δ (fun i => f i*u i) (fun i => g i*v i) := by
  obtain ⟨K,hK,h⟩ := h
  obtain ⟨L,hL,j⟩ := j
  exact ⟨2*(K*L),by positivity,fun i => pr_mul hd (h i) (j i)⟩

theorem uniform_scale {ι : Type*} {δ : ℝ} {f g : ι → ℝ} (s : ℝ)
    (h : UniformPair δ f g) : UniformPair δ (fun i => s*f i) (fun i => s*g i) := by
  obtain ⟨K,hK,h⟩ := h
  exact ⟨|s| * K,by positivity,fun i => pr_scale (h i) (le_refl |s|)⟩

theorem uniform_square {ι : Type*} {δ : ℝ} {f g : ι → ℝ} (hd : 0 ≤ δ)
    (h : UniformPair δ f g) : UniformPair δ (fun i => (f i)^2) (fun i => (g i)^2) := by
  simpa only [pow_two] using uniform_mul hd h h

theorem uniform_inverse_frequency {ι : Type*} {δ L : ℝ} (k D H : ι → ℝ)
    (hd : 0 ≤ δ) (hL : 0 ≤ L) (hk : ∀ i, 1 ≤ k i)
    (hD : ∀ i, (k i)^2/2 ≤ D i) (hH : ∀ i, (k i)^2/2 ≤ H i)
    (hg : ∀ i, |D i-H i| ≤ L*δ) :
    UniformPair δ (fun i => (k i)^2/D i) (fun i => (k i)^2/H i) := by
  exact ⟨2+4*L,by linarith,fun i => normalized_inverse (k i) (D i) (H i) L δ
    (hk i) (hD i) (hH i) hL hd (hg i)⟩

theorem uniform_extract {ι : Type*} {δ : ℝ} (k f g : ι → ℝ)
    (hk : ∀ i, 0 < k i)
    (h : UniformPair δ (fun i => (k i)^4*f i) (fun i => (k i)^4*g i)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ i, |f i-g i| ≤ L*δ/(k i)^4 := by
  obtain ⟨L,hL,h⟩ := h
  exact ⟨L,hL,fun i => unnormalize (hk i) (h i)⟩

end QBIR63
#print axioms QBIR63.uniform_add
#print axioms QBIR63.uniform_sub
#print axioms QBIR63.uniform_mul
#print axioms QBIR63.uniform_scale
#print axioms QBIR63.uniform_square
#print axioms QBIR63.uniform_inverse_frequency
#print axioms QBIR63.uniform_extract

namespace QBIR64
open QBIR48 QBIR60 QBIR61 QBIR62 QBIR63

theorem uniform_neg {ι : Type*} {δ : ℝ} {f g : ι → ℝ}
    (h : UniformPair δ f g) : UniformPair δ (fun i => -f i) (fun i => -g i) := by
  obtain ⟨K,hK,h⟩ := h
  exact ⟨K,hK,fun i => pr_neg (h i)⟩

theorem uniform_cube {ι : Type*} {δ : ℝ} {f g : ι → ℝ} (hd : 0 ≤ δ)
    (h : UniformPair δ f g) : UniformPair δ (fun i => (f i)^3) (fun i => (g i)^3) := by
  simpa only [pow_succ, pow_one] using uniform_mul hd (uniform_square hd h) h

theorem uniform_fourth {ι : Type*} {δ : ℝ} {f g : ι → ℝ} (hd : 0 ≤ δ)
    (h : UniformPair δ f g) : UniformPair δ (fun i => (f i)^4) (fun i => (g i)^4) := by
  have e (x : ℝ) : (x^2)^2 = x^4 := by ring
  simpa only [e] using uniform_square hd (uniform_square hd h)

theorem uniform_reciprocal_square {ι : Type*} {δ : ℝ} (k : ι → ℝ)
    (hd : 0 ≤ δ) (hk : ∀ i, 1 ≤ k i) :
    UniformPair δ (fun i => 1/(k i)^2) (fun i => 1/(k i)^2) := by
  refine ⟨1,by norm_num,fun i => ?_⟩
  have hp : 0 < (k i)^2 := by have := hk i; positivity
  have hq : 1 ≤ (k i)^2 := by nlinarith [hk i, sq_nonneg (k i-1)]
  have hb : 1/(k i)^2 ≤ 1 := (div_le_iff₀ hp).2 (by simpa using hq)
  refine ⟨?_,?_,?_⟩
  · rw [abs_of_nonneg (by positivity)]; exact hb
  · rw [abs_of_nonneg (by positivity)]; exact hb
  · simpa using hd

/-- The full normalized residual polynomial has a single constant on the entire index set. -/
theorem uniform_residual {ι : Type*} {δ : ℝ}
    {r r' a a' z z' c c' e e' b b' u u' v v' : ι → ℝ}
    (hd : 0 ≤ δ) (hr : UniformPair δ r r') (ha : UniformPair δ a a')
    (hz : UniformPair δ z z') (hc : UniformPair δ c c') (he : UniformPair δ e e')
    (hb : UniformPair δ b b') (hu : UniformPair δ u u') (hv : UniformPair δ v v') :
    UniformPair δ
      (fun i => (1/4)*(-e i*u i+r i*z i*b i*u i*v i)+(5/16)*((a i+r i*c i)^2*(u i)^2-(a i)^2*(v i)^2))
      (fun i => (1/4)*(-e' i*u' i+r' i*z' i*b' i*u' i*v' i)+(5/16)*((a' i+r' i*c' i)^2*(u' i)^2-(a' i)^2*(v' i)^2)) :=
  uniform_add (uniform_scale (1/4) (uniform_add (uniform_mul hd (uniform_neg he) hu)
    (uniform_mul hd (uniform_mul hd (uniform_mul hd (uniform_mul hd hr hz) hb) hu) hv)))
    (uniform_scale (5/16) (uniform_sub (uniform_mul hd (uniform_square hd (uniform_add ha (uniform_mul hd hr hc))) (uniform_square hd hu))
      (uniform_mul hd (uniform_square hd ha) (uniform_square hd hv))))

theorem concrete_residual {ι : Type*} {δ : ℝ}
    (k D H B C a a' b b' z z' c c' e e' : ι → ℝ)
    (hd : 0 ≤ δ) (hk : ∀ i, 1 ≤ k i)
    (hD : ∀ i, (k i)^2/2 ≤ D i) (hH : ∀ i, (k i)^2/2 ≤ H i)
    (hB : ∀ i, (k i)^2/2 ≤ B i) (hC : ∀ i, (k i)^2/2 ≤ C i)
    (hDB : ∀ i, B i = D i+z i/(k i)^2) (hHC : ∀ i, C i = H i+z' i/(k i)^2)
    (ha : UniformPair δ a a') (hb : UniformPair δ b b') (hz : UniformPair δ z z')
    (hc : UniformPair δ c c') (he : UniformPair δ e e')
    (hg : ∃ L : ℝ, 0 ≤ L ∧ ∀ i, |D i-H i| ≤ L*δ)
    (hj : ∃ L : ℝ, 0 ≤ L ∧ ∀ i, |B i-C i| ≤ L*δ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ i,
      |(QBIR35.correction (B i) (a i+c i/(k i)^2) (b i+e i/(k i)^2)-QBIR35.correction (D i) (a i) (b i))-
       (QBIR35.correction (C i) (a' i+c' i/(k i)^2) (b' i+e' i/(k i)^2)-QBIR35.correction (H i) (a' i) (b' i))| ≤ L*δ/(k i)^4 := by
  obtain ⟨L,hL,hg⟩ := hg
  obtain ⟨J,hJ,hj⟩ := hj
  have hv := uniform_inverse_frequency k D H hd hL hk hD hH hg
  have hu := uniform_inverse_frequency k B C hd hJ hk hB hC hj
  have hr := uniform_reciprocal_square k hd hk
  have h := uniform_residual hd hr ha hz hc he hb hu hv
  have hp (i : ι) : 0 < k i := lt_of_lt_of_le (by norm_num) (hk i)
  have hn (i : ι) : 0 < (k i)^2/2 := by
    have hi := hp i
    positivity
  have eq1 (i : ι) := residual_factor (k i) (D i) (B i) (a i) (b i) (z i) (c i) (e i)
    (hp i).ne' (lt_of_lt_of_le (hn i) (hD i)).ne' (lt_of_lt_of_le (hn i) (hB i)).ne' (hDB i)
  have eq2 (i : ι) := residual_factor (k i) (H i) (C i) (a' i) (b' i) (z' i) (c' i) (e' i)
    (hp i).ne' (lt_of_lt_of_le (hn i) (hH i)).ne' (lt_of_lt_of_le (hn i) (hC i)).ne' (hHC i)
  apply uniform_extract k _ _ hp
  obtain ⟨K,hK,h⟩ := h
  refine ⟨K,hK,fun i => ?_⟩
  dsimp only
  rw [eq1 i,eq2 i]
  convert h i using 1 <;> ring

end QBIR64
#print axioms QBIR64.uniform_neg
#print axioms QBIR64.uniform_cube
#print axioms QBIR64.uniform_fourth
#print axioms QBIR64.uniform_reciprocal_square
#print axioms QBIR64.uniform_residual
#print axioms QBIR64.concrete_residual

namespace QBIR65
open QBIR48 QBIR60 QBIR61 QBIR62 QBIR63 QBIR64

theorem uniform_correction_jet {ι : Type*} {δ : ℝ}
    {a a' b b' u u' r r' : ι → ℝ}
    (hd : 0 ≤ δ) (ha : UniformPair δ a a') (hb : UniformPair δ b b') (hu : UniformPair δ u u') (hr : UniformPair δ r r') :
    UniformPair δ (fun i => (-1/4)*(b i)*(u i)+(5/16)*(a i)^2*(u i)^2*(r i))
      (fun i => (-1/4)*(b' i)*(u' i)+(5/16)*(a' i)^2*(u' i)^2*(r' i)) :=
  uniform_add (uniform_mul hd (uniform_scale (-1/4) hb) hu)
    (uniform_mul hd (uniform_mul hd (uniform_scale (5/16) (uniform_square hd ha)) (uniform_square hd hu)) hr)

theorem uniform_first_jet {ι : Type*} {δ : ℝ}
    {a a' b b' c c' u u' r r' : ι → ℝ}
    (hd : 0 ≤ δ) (ha : UniformPair δ a a') (hb : UniformPair δ b b') (hc : UniformPair δ c c') (hu : UniformPair δ u u') (hr : UniformPair δ r r') :
    UniformPair δ (fun i => (-1/4)*(c i)*(u i)+(7/8)*(a i)*(b i)*(u i)^2*(r i)-(5/8)*(a i)^3*(u i)^3*(r i)^2)
      (fun i => (-1/4)*(c' i)*(u' i)+(7/8)*(a' i)*(b' i)*(u' i)^2*(r' i)-(5/8)*(a' i)^3*(u' i)^3*(r' i)^2) :=
  uniform_sub (uniform_add (uniform_mul hd (uniform_scale (-1/4) hc) hu)
    (uniform_mul hd (uniform_mul hd (uniform_mul hd (uniform_scale (7/8) ha) hb) (uniform_square hd hu)) hr))
    (uniform_mul hd (uniform_mul hd (uniform_scale (5/8) (uniform_cube hd ha)) (uniform_cube hd hu)) (uniform_square hd hr))

theorem uniform_second_jet {ι : Type*} {δ : ℝ}
    {a a' b b' c c' d d' u u' r r' : ι → ℝ}
    (hd : 0 ≤ δ) (ha : UniformPair δ a a') (hb : UniformPair δ b b') (hc : UniformPair δ c c') (he : UniformPair δ d d') (hu : UniformPair δ u u') (hr : UniformPair δ r r') :
    UniformPair δ (fun i => (-1/4)*(d i)*(u i)+(9/8*(a i)*(c i)+7/8*(b i)^2)*(u i)^2*(r i)-(29/8)*(a i)^2*(b i)*(u i)^3*(r i)^2+(15/8)*(a i)^4*(u i)^4*(r i)^3)
      (fun i => (-1/4)*(d' i)*(u' i)+(9/8*(a' i)*(c' i)+7/8*(b' i)^2)*(u' i)^2*(r' i)-(29/8)*(a' i)^2*(b' i)*(u' i)^3*(r' i)^2+(15/8)*(a' i)^4*(u' i)^4*(r' i)^3) :=
  uniform_add (uniform_sub (uniform_add (uniform_mul hd (uniform_scale (-1/4) he) hu)
    (uniform_mul hd (uniform_mul hd (uniform_add (uniform_mul hd (uniform_scale (9/8) ha) hc)
      (uniform_scale (7/8) (uniform_square hd hb))) (uniform_square hd hu)) hr))
    (uniform_mul hd (uniform_mul hd (uniform_mul hd (uniform_scale (29/8) (uniform_square hd ha)) hb)
      (uniform_cube hd hu)) (uniform_square hd hr)))
    (uniform_mul hd (uniform_mul hd (uniform_scale (15/8) (uniform_fourth hd ha)) (uniform_fourth hd hu)) (uniform_cube hd hr))

/-- Uniform bounds for the normalized correction follow from the physical jets. -/
theorem correction_from_jets {ι : Type*} {δ : ℝ}
    (k D H a a' b b' : ι → ℝ) (hd : 0 ≤ δ) (hk : ∀ i, 1 ≤ k i)
    (hD : ∀ i, (k i)^2/2 ≤ D i) (hH : ∀ i, (k i)^2/2 ≤ H i)
    (ha : UniformPair δ a a') (hb : UniformPair δ b b')
    (hg : ∃ L : ℝ, 0 ≤ L ∧ ∀ i, |D i-H i| ≤ L*δ) :
    UniformPair δ (fun i => (k i)^2*QBIR35.correction (D i) (a i) (b i))
      (fun i => (k i)^2*QBIR35.correction (H i) (a' i) (b' i)) := by
  obtain ⟨L,hL,hg⟩ := hg
  have h := uniform_correction_jet hd ha hb
    (uniform_inverse_frequency k D H hd hL hk hD hH hg)
    (uniform_reciprocal_square k hd hk)
  obtain ⟨K,hK,h⟩ := h
  refine ⟨K,hK,fun i => ?_⟩
  have hp : 0 < k i := lt_of_lt_of_le (by norm_num) (hk i)
  have hs : 0 < (k i)^2/2 := by positivity
  dsimp only
  rw [normalized_correction _ _ _ _ hp.ne' (lt_of_lt_of_le hs (hD i)).ne',
    normalized_correction _ _ _ _ hp.ne' (lt_of_lt_of_le hs (hH i)).ne']
  exact h i

/-- Uniform bounds for the normalized correction follow from the physical jets. -/
theorem first_from_jets {ι : Type*} {δ : ℝ}
    (k D H a a' b b' c c' : ι → ℝ) (hd : 0 ≤ δ) (hk : ∀ i, 1 ≤ k i)
    (hD : ∀ i, (k i)^2/2 ≤ D i) (hH : ∀ i, (k i)^2/2 ≤ H i)
    (ha : UniformPair δ a a') (hb : UniformPair δ b b')
    (hc : UniformPair δ c c') 
    (hg : ∃ L : ℝ, 0 ≤ L ∧ ∀ i, |D i-H i| ≤ L*δ) :
    UniformPair δ (fun i => (k i)^2*QBIR37Jets.jetFirst (D i) (a i) (b i) (c i))
      (fun i => (k i)^2*QBIR37Jets.jetFirst (H i) (a' i) (b' i) (c' i)) := by
  obtain ⟨L,hL,hg⟩ := hg
  have h := uniform_first_jet hd ha hb hc
    (uniform_inverse_frequency k D H hd hL hk hD hH hg)
    (uniform_reciprocal_square k hd hk)
  obtain ⟨K,hK,h⟩ := h
  refine ⟨K,hK,fun i => ?_⟩
  have hp : 0 < k i := lt_of_lt_of_le (by norm_num) (hk i)
  have hs : 0 < (k i)^2/2 := by positivity
  dsimp only
  rw [normalized_first _ _ _ _ _ hp.ne' (lt_of_lt_of_le hs (hD i)).ne',
    normalized_first _ _ _ _ _ hp.ne' (lt_of_lt_of_le hs (hH i)).ne']
  exact h i

/-- Uniform bounds for the normalized correction follow from the physical jets. -/
theorem second_from_jets {ι : Type*} {δ : ℝ}
    (k D H a a' b b' c c' d d' : ι → ℝ) (hd : 0 ≤ δ) (hk : ∀ i, 1 ≤ k i)
    (hD : ∀ i, (k i)^2/2 ≤ D i) (hH : ∀ i, (k i)^2/2 ≤ H i)
    (ha : UniformPair δ a a') (hb : UniformPair δ b b')
    (hc : UniformPair δ c c') (he : UniformPair δ d d') 
    (hg : ∃ L : ℝ, 0 ≤ L ∧ ∀ i, |D i-H i| ≤ L*δ) :
    UniformPair δ (fun i => (k i)^2*QBIR37Jets.second (D i) (a i) (b i) (c i) (d i))
      (fun i => (k i)^2*QBIR37Jets.second (H i) (a' i) (b' i) (c' i) (d' i)) := by
  obtain ⟨L,hL,hg⟩ := hg
  have h := uniform_second_jet hd ha hb hc he
    (uniform_inverse_frequency k D H hd hL hk hD hH hg)
    (uniform_reciprocal_square k hd hk)
  obtain ⟨K,hK,h⟩ := h
  refine ⟨K,hK,fun i => ?_⟩
  have hp : 0 < k i := lt_of_lt_of_le (by norm_num) (hk i)
  have hs : 0 < (k i)^2/2 := by positivity
  dsimp only
  rw [normalized_second _ _ _ _ _ _ hp.ne' (lt_of_lt_of_le hs (hD i)).ne',
    normalized_second _ _ _ _ _ _ hp.ne' (lt_of_lt_of_le hs (hH i)).ne']
  exact h i

end QBIR65
#print axioms QBIR65.uniform_correction_jet
#print axioms QBIR65.uniform_first_jet
#print axioms QBIR65.uniform_second_jet
#print axioms QBIR65.correction_from_jets
#print axioms QBIR65.first_from_jets
#print axioms QBIR65.second_from_jets

namespace QBIR66
open QBIR48 QBIR63 QBIR64 QBIR65

/-- A uniform pair controls the unnormalized difference. -/
theorem pair_gap {ι : Type*} {δ : ℝ} {f g : ι → ℝ}
    (h : UniformPair δ f g) : ∃ L : ℝ, 0 ≤ L ∧ ∀ i, |f i-g i| ≤ L*δ := by
  obtain ⟨L,hL,h⟩ := h
  exact ⟨L,hL,fun i => (h i).2.2⟩

/-- The corrected frequency inherits a uniform difference bound. -/
theorem corrected_gap {ι : Type*} {δ : ℝ} (k D H z z' : ι → ℝ)
    (hd : 0 ≤ δ) (hk : ∀ i, 1 ≤ k i)
    (hg : ∃ L : ℝ, 0 ≤ L ∧ ∀ i, |D i-H i| ≤ L*δ)
    (hz : UniformPair δ z z') :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ i,
      |(D i+z i/(k i)^2)-(H i+z' i/(k i)^2)| ≤ L*δ := by
  obtain ⟨L,hL,hg⟩ := hg
  obtain ⟨J,hJ,hj⟩ := pair_gap (uniform_mul hd hz (uniform_reciprocal_square k hd hk))
  refine ⟨L+J,add_nonneg hL hJ,fun i => ?_⟩
  have he : (D i+z i/(k i)^2)-(H i+z' i/(k i)^2) =
      (D i-H i)+(z i/(k i)^2-z' i/(k i)^2) := by ring
  rw [he]
  have hj' : |z i/(k i)^2-z' i/(k i)^2| ≤ J*δ := by
    simpa only [div_eq_mul_inv, one_mul] using hj i
  calc
    _ ≤ |D i-H i|+|z i/(k i)^2-z' i/(k i)^2| := abs_add_le _ _
    _ ≤ (L+J)*δ := by rw [add_mul]; exact add_le_add (hg i) hj'

end QBIR66
#print axioms QBIR66.pair_gap
#print axioms QBIR66.corrected_gap

namespace QBIR67
open QBIR48 QBIR63 QBIR64 QBIR65 QBIR66

/-- Close the residual estimate using only the original frequency jets and
    coercivity of the original and corrected frequencies. -/
theorem residual_from_jets {ι : Type*} {δ : ℝ}
    (k D H a a' b b' c c' d d' : ι → ℝ)
    (hd : 0 ≤ δ) (hk : ∀ i, 1 ≤ k i)
    (hD : ∀ i, (k i)^2/2 ≤ D i) (hH : ∀ i, (k i)^2/2 ≤ H i)
    (ha : UniformPair δ a a') (hb : UniformPair δ b b')
    (hc : UniformPair δ c c') (he : UniformPair δ d d')
    (hg : ∃ L : ℝ, 0 ≤ L ∧ ∀ i, |D i-H i| ≤ L*δ)
    (hB : ∀ i, (k i)^2/2 ≤ D i+QBIR35.correction (D i) (a i) (b i))
    (hC : ∀ i, (k i)^2/2 ≤ H i+QBIR35.correction (H i) (a' i) (b' i)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ i,
      |(QBIR35.correction (D i+QBIR35.correction (D i) (a i) (b i))
          (a i+QBIR37Jets.jetFirst (D i) (a i) (b i) (c i))
          (b i+QBIR37Jets.second (D i) (a i) (b i) (c i) (d i))-
          QBIR35.correction (D i) (a i) (b i))-
       (QBIR35.correction (H i+QBIR35.correction (H i) (a' i) (b' i))
          (a' i+QBIR37Jets.jetFirst (H i) (a' i) (b' i) (c' i))
          (b' i+QBIR37Jets.second (H i) (a' i) (b' i) (c' i) (d' i))-
          QBIR35.correction (H i) (a' i) (b' i))| ≤ L*δ/(k i)^4 := by
  have hz := correction_from_jets k D H a a' b b' hd hk hD hH ha hb hg
  have hf := first_from_jets k D H a a' b b' c c' hd hk hD hH ha hb hc hg
  have hs := second_from_jets k D H a a' b b' c c' d d' hd hk hD hH ha hb hc he hg
  have cancel (i : ι) (x : ℝ) : (k i)^2*x/(k i)^2=x := by
    have hp : 0 < k i := lt_of_lt_of_le (by norm_num) (hk i)
    field_simp [hp.ne']
  have hj := corrected_gap k D H _ _ hd hk hg hz
  simp only [cancel] at hj
  have h := concrete_residual k D H
    (fun i => D i+QBIR35.correction (D i) (a i) (b i))
    (fun i => H i+QBIR35.correction (H i) (a' i) (b' i))
    a a' b b' _ _ _ _ _ _ hd hk hD hH hB hC
    (fun i => by rw [cancel])
    (fun i => by rw [cancel]) ha hb hz hf hs hg hj
  simpa only [cancel] using h

/-- Coercivity on a uniform ultraviolet tail from a normalized correction bound. -/
theorem tail_coercive (k D z K : ℝ) (hk : 1 ≤ k)
    (hD : k^2 ≤ D) (hz : |z| ≤ K) (hK : 2*K ≤ k^4) :
    k^2/2 ≤ D+z/k^2 := by
  have hp : 0 < k := lt_of_lt_of_le (by norm_num) hk
  have hq : 0 < k^2 := by positivity
  have h : -k^2/2 ≤ z/k^2 := by
    apply (le_div_iff₀ hq).2
    have hn := neg_abs_le z
    nlinarith only [hn,hz,hK]
  linarith

end QBIR67
#print axioms QBIR67.residual_from_jets
#print axioms QBIR67.tail_coercive

namespace QBIR68
open QBIR48 QBIR63 QBIR65 QBIR67

/-- Uniform coercivity follows on the tail from the normalized correction. -/
theorem uniform_tail {ι : Type*} {δ : ℝ} (k D H a a' b b' : ι → ℝ)
    (hd : 0 ≤ δ) (hk : ∀ i, 1 ≤ k i)
    (hD : ∀ i, (k i)^2 ≤ D i) (hH : ∀ i, (k i)^2 ≤ H i)
    (ha : UniformPair δ a a') (hb : UniformPair δ b b')
    (hg : ∃ L : ℝ, 0 ≤ L ∧ ∀ i, |D i-H i| ≤ L*δ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ i, 2*K ≤ (k i)^4 →
      (k i)^2/2 ≤ D i+QBIR35.correction (D i) (a i) (b i) ∧
      (k i)^2/2 ≤ H i+QBIR35.correction (H i) (a' i) (b' i) := by
  have hD' : ∀ i, (k i)^2/2 ≤ D i := fun i => by linarith [hD i, sq_nonneg (k i)]
  have hH' : ∀ i, (k i)^2/2 ≤ H i := fun i => by linarith [hH i, sq_nonneg (k i)]
  obtain ⟨K,hK,h⟩ := correction_from_jets k D H a a' b b' hd hk hD' hH' ha hb hg
  refine ⟨K,hK,fun i hi => ?_⟩
  have hp : 0 < k i := lt_of_lt_of_le (by norm_num) (hk i)
  have cancel (x : ℝ) : (k i)^2*x/(k i)^2=x := by field_simp [hp.ne']
  exact ⟨by simpa only [cancel] using tail_coercive (k i) (D i) _ K (hk i) (hD i) (h i).1 hi,
    by simpa only [cancel] using tail_coercive (k i) (H i) _ K (hk i) (hH i) (h i).2.1 hi⟩

/-- Convert a uniform energy majorant into a radial covariance majorant. -/
theorem radial_energy_pair (k D H X Y Z U V W A δ : ℝ)
    (hk : 0 < k) (hA : 0 ≤ A) (hd : 0 ≤ δ)
    (hD : k^2 ≤ D) (hH : k^2 ≤ H)
    (hX : D^2*X^2+2*D*Y^2+Z^2 ≤ A^2/k^8)
    (hU : H^2*U^2+2*H*V^2+W^2 ≤ A^2/k^8)
    (hgap : D^2*(X-U)^2+2*D*(Y-V)^2+(Z-W)^2 ≤ (A*δ)^2/k^8) :
    Pr (A/k^4) δ (k^2*X) (k^2*U) := by
  refine ⟨QBIR58.radial_position k X A hk (QBIR58.position_sixth k D X Y Z A hk hA hD hX),
    QBIR58.radial_position k U A hk (QBIR58.position_sixth k H U V W A hk hA hH hU), ?_⟩
  have h := QBIR59.radial_difference k D (X-U) (Y-V) (Z-W) A δ hk hA hd hD hgap
  have e : k^2*X-k^2*U = k^2*(X-U) := by ring
  rw [e]
  convert h using 1
  ring

/-- Sum the radial covariance differences with a summable UV majorant. -/
theorem radial_total {ι : Type*} (k D H X Y Z U V W : ι → ℝ) (A δ : ℝ)
    (hk : ∀ i, 0 < k i) (hA : 0 ≤ A) (hd : 0 ≤ δ)
    (hD : ∀ i, (k i)^2 ≤ D i) (hH : ∀ i, (k i)^2 ≤ H i)
    (hX : ∀ i, (D i)^2*(X i)^2+2*D i*(Y i)^2+(Z i)^2 ≤ A^2/(k i)^8)
    (hU : ∀ i, (H i)^2*(U i)^2+2*H i*(V i)^2+(W i)^2 ≤ A^2/(k i)^8)
    (hg : ∀ i, (D i)^2*(X i-U i)^2+2*D i*(Y i-V i)^2+(Z i-W i)^2 ≤ (A*δ)^2/(k i)^8)
    (hs : Summable (fun i => A/(k i)^4)) :
    Pr (∑' i, A/(k i)^4) δ (∑' i, (k i)^2*X i) (∑' i, (k i)^2*U i) := by
  apply QBIR52.pr_tsum hs
  intro i
  exact radial_energy_pair (k i) (D i) (H i) (X i) (Y i) (Z i) (U i) (V i) (W i)
    A δ (hk i) hA hd (hD i) (hH i) (hX i) (hU i) (hg i)

/-- Propagate an eighth-order energy bound through the integrated estimate. -/
theorem energy_envelope (k C T t I B E : ℝ) (hk : 0 < k)
    (hC : 0 ≤ C) (ht : 0 ≤ t) (hT : t ≤ T) (hI : 0 ≤ I) (hB : 0 ≤ B)
    (he : E ≤ Real.exp (C*t)*(I/k^8+B/k^8*t)) :
    E ≤ Real.exp (C*T)*(I+B*T)/k^8 := by
  have h1 : Real.exp (C*t) ≤ Real.exp (C*T) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hT hC)
  have h2 : I+B*t ≤ I+B*T := by
    linarith [mul_le_mul_of_nonneg_left hT hB]
  have h3 : 0 ≤ I+B*t := by positivity
  calc
    E ≤ Real.exp (C*t)*(I/k^8+B/k^8*t) := he
    _ = Real.exp (C*t)*(I+B*t)/k^8 := by ring
    _ ≤ Real.exp (C*T)*(I+B*T)/k^8 := by
      exact div_le_div_of_nonneg_right (mul_le_mul h1 h2 h3 (Real.exp_pos _).le) (pow_nonneg hk.le 8)

/-- Difference forcing from the reference energy and residual forcing. -/
theorem forcing_envelope (k D H L U V W F G E B : ℝ)
    (hk : 0 < k) (hD : 0 ≤ D) (hH : k^2 ≤ H) (hc : D ≤ 2*H)
    (he : H^2*U^2+2*H*V^2+W^2 ≤ E) (hE : 0 ≤ E)
    (hf : 4*D*F^2+2*G^2 ≤ B) :
    2*D*(F-L*U)^2+(G-2*L*V)^2 ≤ B+8*L^2*E/k^2 := by
  have hp : 0 < H := lt_of_lt_of_le (pow_pos hk 2) hH
  have h1 := QBIR59.difference_forcing D L U V F G hD
  have h2 := QBIR59.geometric_forcing D H L U V W E hD hp hc he
  have h3 : 8*L^2*E/H ≤ 8*L^2*E/k^2 := by
    exact div_le_div_of_nonneg_left (by positivity) (pow_pos hk 2) hH
  linarith

/-- Summable radial majorants imply absolute convergence of the source. -/
theorem radial_summable {ι : Type*} (k X : ι → ℝ) (A : ℝ)
    (hk : ∀ i, 0 < k i) (h : ∀ i, |X i| ≤ A/(k i)^6)
    (hs : Summable (fun i => A/(k i)^4)) : Summable (fun i => (k i)^2*X i) := by
  apply Summable.of_norm_bounded hs
  intro i
  rw [Real.norm_eq_abs]
  exact QBIR58.radial_position (k i) (X i) A (hk i) (h i)

/-- A uniform paired radial bound gives a source difference estimate. -/
theorem radial_total_gap {ι : Type*} (k X U : ι → ℝ) (A δ : ℝ)
    (hs : Summable (fun i => A/(k i)^4))
    (h : ∀ i, Pr (A/(k i)^4) δ ((k i)^2*X i) ((k i)^2*U i)) :
    |(∑' i, (k i)^2*X i)-(∑' i, (k i)^2*U i)| ≤ (∑' i, A/(k i)^4)*δ :=
  (QBIR52.pr_tsum hs h).2.2

end QBIR68
#print axioms QBIR68.uniform_tail
#print axioms QBIR68.radial_energy_pair
#print axioms QBIR68.radial_total
#print axioms QBIR68.energy_envelope
#print axioms QBIR68.forcing_envelope
#print axioms QBIR68.radial_summable
#print axioms QBIR68.radial_total_gap

namespace QBIR69
open Set QBIR48 QBIR63 QBIR67 QBIR68

def energy (D X Y Z : ℝ) : ℝ := D^2*X^2+2*D*Y^2+Z^2

theorem energy_nonneg (D X Y Z : ℝ) (hD : 0 ≤ D) : 0 ≤ energy D X Y Z := by
  unfold energy
  positivity

theorem tail_pair {ι : Type*} {δ : ℝ} {f g : ι → ℝ} (p : ι → Prop)
    (h : UniformPair δ f g) : UniformPair δ (fun i : Subtype p => f i.val) (fun i : Subtype p => g i.val) := by
  obtain ⟨K,hK,h⟩ := h
  exact ⟨K,hK,fun i => h i.val⟩

theorem tail_gap {ι : Type*} {δ : ℝ} {f g : ι → ℝ} (p : ι → Prop)
    (h : ∃ L : ℝ, 0 ≤ L ∧ ∀ i, |f i-g i| ≤ L*δ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ i : Subtype p, |f i.val-g i.val| ≤ L*δ := by
  obtain ⟨L,hL,h⟩ := h
  exact ⟨L,hL,fun i => h i.val⟩

theorem geometric_envelope (k L E A J δ : ℝ) (hk : 1 ≤ k)
    (_hA : 0 ≤ A) (hJ : 0 ≤ J) (hd : 0 ≤ δ)
    (hL : |L| ≤ J*δ) (hE : E ≤ A^2/k^8) :
    8*L^2*E/k^2 ≤ 8*J^2*δ^2*A^2/k^8 := by
  have hp : 0 < k := lt_of_lt_of_le (by norm_num) hk
  have hq : 1 ≤ k^2 := by nlinarith
  have hl : L^2 ≤ (J*δ)^2 := by
    have hh := mul_nonneg (sub_nonneg.mpr hL) (show 0 ≤ J*δ+|L| by positivity)
    nlinarith only [hh,sq_abs L]
  have h1 := mul_le_mul_of_nonneg_left hE (show 0 ≤ 8*L^2 by positivity)
  have h2 := mul_le_mul_of_nonneg_right hl (show 0 ≤ 8*(A^2/k^8) by positivity)
  have h3 : 8*L^2*E ≤ 8*J^2*δ^2*A^2/k^8 := by
    calc
      _ ≤ 8*L^2*(A^2/k^8) := h1
      _ ≤ 8*(A^2/k^8)*(J*δ)^2 := by nlinarith only [h2]
      _ = _ := by ring
  calc
    _ ≤ (8*J^2*δ^2*A^2/k^8)/k^2 := div_le_div_of_nonneg_right h3 (sq_nonneg k)
    _ ≤ _ := by
      apply (div_le_iff₀ (pow_pos hp 2)).2
      exact le_mul_of_one_le_right (by positivity) hq

theorem forcing_closed (k D H L U V W F G A J B δ : ℝ)
    (hk : 1 ≤ k) (hD : 0 ≤ D) (hH : k^2 ≤ H) (hc : D ≤ 2*H)
    (hA : 0 ≤ A) (hJ : 0 ≤ J) (hd : 0 ≤ δ)
    (hL : |L| ≤ J*δ) (he : energy H U V W ≤ A^2/k^8)
    (hf : 4*D*F^2+2*G^2 ≤ B*δ^2/k^8) :
    2*D*(F-L*U)^2+(G-2*L*V)^2 ≤ (B+8*J^2*A^2)*δ^2/k^8 := by
  have hp : 0 < k := lt_of_lt_of_le (by norm_num) hk
  have h := forcing_envelope k D H L U V W F G (A^2/k^8) (B*δ^2/k^8)
    hp hD hH hc he (by positivity) hf
  have j := geometric_envelope k L (A^2/k^8) A J δ hk hA hJ hd hL (le_refl _)
  calc
    _ ≤ B*δ^2/k^8+8*L^2*(A^2/k^8)/k^2 := h
    _ ≤ B*δ^2/k^8+8*J^2*δ^2*A^2/k^8 := add_le_add_right j _
    _ = _ := by ring

theorem energy_amplitude (C T I B : ℝ) (hT : 0 ≤ T) (hI : 0 ≤ I) (hB : 0 ≤ B) :
    ∃ A : ℝ, 0 ≤ A ∧ A^2 = Real.exp (C*T)*(I+B*T) := by
  refine ⟨Real.sqrt (Real.exp (C*T)*(I+B*T)), Real.sqrt_nonneg _, ?_⟩
  exact Real.sq_sqrt (by positivity)

theorem propagated_amplitude (k C T t I B E : ℝ) (hk : 0 < k)
    (hC : 0 ≤ C) (ht : 0 ≤ t) (hT : t ≤ T) (hI : 0 ≤ I) (hB : 0 ≤ B)
    (he : E ≤ Real.exp (C*t)*(I/k^8+B/k^8*t)) :
    E ≤ (Real.sqrt (Real.exp (C*T)*(I+B*T)))^2/k^8 := by
  have ht' : 0 ≤ T := ht.trans hT
  rw [Real.sq_sqrt (show 0 ≤ Real.exp (C*T)*(I+B*T) by exact mul_nonneg (Real.exp_pos _).le (add_nonneg hI (mul_nonneg hB ht')))]
  exact energy_envelope k C T t I B E hk hC ht hT hI hB he

theorem zero_initial_amplitude (k C T t B E : ℝ) (hk : 0 < k)
    (hC : 0 ≤ C) (ht : 0 ≤ t) (hT : t ≤ T) (hB : 0 ≤ B)
    (he : E ≤ Real.exp (C*t)*(B/k^8*t)) :
    E ≤ Real.exp (C*T)*(B*T)/k^8 := by
  have h := energy_envelope k C T t 0 B E hk hC ht hT (le_refl 0) hB (by simpa using he)
  simpa using h

end QBIR69
#print axioms QBIR69.energy_nonneg
#print axioms QBIR69.tail_pair
#print axioms QBIR69.tail_gap
#print axioms QBIR69.geometric_envelope
#print axioms QBIR69.forcing_closed
#print axioms QBIR69.energy_amplitude
#print axioms QBIR69.propagated_amplitude
#print axioms QBIR69.zero_initial_amplitude

namespace QBIR70
open Set QBIR48 QBIR68 QBIR69

theorem mode_energy (k M T t I B : ℝ) (D X Y Z d F G : ℝ → ℝ)
    (hk : 0 < k) (hM : 0 ≤ M) (ht : 0 ≤ t) (hT : t ≤ T)
    (hI : 0 ≤ I) (hB : 0 ≤ B)
    (hd : ∀ s, HasDerivAt D (d s) s)
    (hx : ∀ s, HasDerivAt X (2*Y s) s)
    (hy : ∀ s, HasDerivAt Y (Z s-D s*X s+F s) s)
    (hz : ∀ s, HasDerivAt Z (-2*D s*Y s+G s) s)
    (hp : ∀ s ∈ Icc 0 t, 0 ≤ D s)
    (hm : ∀ s ∈ Icc 0 t, d s ≤ M*D s)
    (hi : energy (D 0) (X 0) (Y 0) (Z 0) ≤ I/k^8)
    (hf : ∀ s ∈ Icc 0 t, 2*D s*(F s)^2+(G s)^2 ≤ B/k^8) :
    energy (D t) (X t) (Y t) (Z t) ≤
      (Real.sqrt (Real.exp ((2*M+1)*T)*(I+B*T)))^2/k^8 := by
  have h := QBIR58.covariance_integrated D X Y Z d F G M (B/k^8) t hM
    (by positivity) ht hd hx hy hz hp hm hf
  apply propagated_amplitude k (2*M+1) T t I B _ hk (by linarith) ht hT hI hB
  unfold energy at hi ⊢
  exact h.trans (mul_le_mul_of_nonneg_left (by linarith only [hi]) (Real.exp_pos _).le)

theorem mode_gap_energy (k M T t I B A J δ : ℝ)
    (D H X Y Z U V W d F G P Q : ℝ → ℝ)
    (hk : 1 ≤ k) (hM : 0 ≤ M) (ht : 0 ≤ t) (hT : t ≤ T)
    (hI : 0 ≤ I) (hB : 0 ≤ B) (hA : 0 ≤ A) (hJ : 0 ≤ J) (hδ : 0 ≤ δ)
    (hd : ∀ s, HasDerivAt D (d s) s)
    (hx : ∀ s, HasDerivAt X (2*Y s) s)
    (hy : ∀ s, HasDerivAt Y (Z s-D s*X s+F s) s)
    (hz : ∀ s, HasDerivAt Z (-2*D s*Y s+G s) s)
    (hu : ∀ s, HasDerivAt U (2*V s) s)
    (hv : ∀ s, HasDerivAt V (W s-H s*U s+P s) s)
    (hw : ∀ s, HasDerivAt W (-2*H s*V s+Q s) s)
    (hp : ∀ s ∈ Icc 0 t, 0 ≤ D s)
    (hm : ∀ s ∈ Icc 0 t, d s ≤ M*D s)
    (hh : ∀ s ∈ Icc 0 t, k^2 ≤ H s)
    (hc : ∀ s ∈ Icc 0 t, D s ≤ 2*H s)
    (hg : ∀ s ∈ Icc 0 t, |D s-H s| ≤ J*δ)
    (he : ∀ s ∈ Icc 0 t, energy (H s) (U s) (V s) (W s) ≤ A^2/k^8)
    (hi : energy (D 0) (X 0-U 0) (Y 0-V 0) (Z 0-W 0) ≤ I*δ^2/k^8)
    (hf : ∀ s ∈ Icc 0 t, 4*D s*(F s-P s)^2+2*(G s-Q s)^2 ≤ B*δ^2/k^8) :
    energy (D t) (X t-U t) (Y t-V t) (Z t-W t) ≤
      Real.exp ((2*M+1)*T)*(I+(B+8*J^2*A^2)*T)*δ^2/k^8 := by
  have hk' : 0 < k := lt_of_lt_of_le (by norm_num) hk
  let b := B+8*J^2*A^2
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have h := QBIR59.integrated_difference D H X Y Z U V W d F G P Q M (b*δ^2/k^8) t
    hM (by positivity) ht hd hx hy hz hu hv hw hp hm (fun s hs =>
      forcing_closed k (D s) (H s) (D s-H s) (U s) (V s) (W s) (F s-P s) (G s-Q s)
        A J B δ hk (hp s hs) (hh s hs) (hc s hs) hA hJ hδ (hg s hs) (he s hs) (hf s hs))
  have h' : energy (D t) (X t-U t) (Y t-V t) (Z t-W t) ≤
      Real.exp ((2*M+1)*t)*(I*δ^2/k^8+b*δ^2/k^8*t) := by
    unfold energy at hi ⊢
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith only [hi]) (Real.exp_pos _).le)
  have r := energy_envelope k (2*M+1) T t (I*δ^2) (b*δ^2) _ hk' (by linarith)
    ht hT (by positivity) (by positivity) h'
  dsimp [b] at r
  calc
    _ ≤ _ := r
    _ = _ := by ring

theorem gap_amplitude (C T I B δ k E : ℝ) (hT : 0 ≤ T) (hI : 0 ≤ I) (hB : 0 ≤ B)
    (he : E ≤ Real.exp (C*T)*(I+B*T)*δ^2/k^8) :
    E ≤ (Real.sqrt (Real.exp (C*T)*(I+B*T))*δ)^2/k^8 := by
  rw [mul_pow, Real.sq_sqrt (show 0 ≤ Real.exp (C*T)*(I+B*T) by positivity)]
  exact he

theorem residual_square (k R B δ : ℝ) (hk : 0 < k) (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (h : |R| ≤ B*δ/k^4) : R^2 ≤ B^2*δ^2/k^8 := by
  have hh := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ B*δ/k^4+|R| by positivity)
  have hq : R^2 ≤ (B*δ/k^4)^2 := by nlinarith only [hh,sq_abs R]
  calc
    _ ≤ _ := hq
    _ = _ := by ring

theorem frequency_comparable (k D H J δ : ℝ) (hH : k^2 ≤ H)
    (hg : |D-H| ≤ J*δ) (ht : J*δ ≤ k^2) : D ≤ 2*H := by
  linarith [le_abs_self (D-H)]

theorem derivative_ratio (k D d M : ℝ) (hk : 1 ≤ k) (hD : k^2 ≤ D)
    (hM : 0 ≤ M) (hd : d ≤ M) : d ≤ M*D := by
  have h : 1 ≤ D := by nlinarith
  exact hd.trans (by simpa using mul_le_mul_of_nonneg_left h hM)

theorem zero_energy (D X Y Z : ℝ) (hD : 0 < D) (h : energy D X Y Z ≤ 0) : X = 0 := by
  unfold energy at h
  have h1 : 0 ≤ 2*D*Y^2 := by positivity
  have h2 : D^2*X^2 ≤ 0 := by nlinarith only [h,h1,sq_nonneg Z]
  by_contra hn
  have hh := mul_pos (pow_pos hD 2) (pow_pos (abs_pos.mpr hn) 2)
  rw [sq_abs] at hh
  exact (not_lt_of_ge h2) hh

end QBIR70

#print axioms QBIR70.mode_energy
#print axioms QBIR70.mode_gap_energy
#print axioms QBIR70.gap_amplitude
#print axioms QBIR70.residual_square
#print axioms QBIR70.frequency_comparable
#print axioms QBIR70.derivative_ratio
#print axioms QBIR70.zero_energy

namespace QBIR71
open Set QBIR48 QBIR69 QBIR70

/-- FHT one-mode architecture: propagate both absolute and difference energies
    and extract the radial scalar remainder with a single constant. -/
theorem one_volterra (k M T t I B A J δ : ℝ)
    (D H X Y Z U V W d e F G P Q : ℝ → ℝ)
    (hk : 1 ≤ k) (hM : 0 ≤ M) (ht : 0 ≤ t) (hT : t ≤ T)
    (hI : 0 ≤ I) (hB : 0 ≤ B) (hA : 0 ≤ A) (hJ : 0 ≤ J) (hδ : 0 ≤ δ)
    (hd : ∀ s, HasDerivAt D (d s) s) (he' : ∀ s, HasDerivAt H (e s) s)
    (hx : ∀ s, HasDerivAt X (2*Y s) s)
    (hy : ∀ s, HasDerivAt Y (Z s-D s*X s+F s) s)
    (hz : ∀ s, HasDerivAt Z (-2*D s*Y s+G s) s)
    (hu : ∀ s, HasDerivAt U (2*V s) s)
    (hv : ∀ s, HasDerivAt V (W s-H s*U s+P s) s)
    (hw : ∀ s, HasDerivAt W (-2*H s*V s+Q s) s)
    (hp : ∀ s ∈ Icc 0 t, k^2 ≤ D s)
    (hh : ∀ s ∈ Icc 0 t, k^2 ≤ H s)
    (hm : ∀ s ∈ Icc 0 t, d s ≤ M*D s)
    (hn : ∀ s ∈ Icc 0 t, e s ≤ M*H s)
    (hc : ∀ s ∈ Icc 0 t, D s ≤ 2*H s)
    (hg : ∀ s ∈ Icc 0 t, |D s-H s| ≤ J*δ)
    (hi : energy (D 0) (X 0) (Y 0) (Z 0) ≤ I/k^8)
    (hj : energy (H 0) (U 0) (V 0) (W 0) ≤ I/k^8)
    (hf : ∀ s ∈ Icc 0 t, 2*D s*(F s)^2+(G s)^2 ≤ B/k^8)
    (hq : ∀ s ∈ Icc 0 t, 2*H s*(P s)^2+(Q s)^2 ≤ B/k^8)
    (hig : energy (D 0) (X 0-U 0) (Y 0-V 0) (Z 0-W 0) ≤ I*δ^2/k^8)
    (hfg : ∀ s ∈ Icc 0 t, 4*D s*(F s-P s)^2+2*(G s-Q s)^2 ≤ B*δ^2/k^8)
    (ha : A = Real.sqrt (Real.exp ((2*M+1)*T)*(I+B*T))) :
    Pr ((A+Real.sqrt (Real.exp ((2*M+1)*T)*(I+(B+8*J^2*A^2)*T)))/k^4)
      δ (k^2*X t) (k^2*U t) := by
  have kp : 0 < k := lt_of_lt_of_le (by norm_num) hk
  have pd : ∀ s ∈ Icc 0 t, 0 ≤ D s := fun s hs => (sq_nonneg k).trans (hp s hs)
  have ph : ∀ s ∈ Icc 0 t, 0 ≤ H s := fun s hs => (sq_nonneg k).trans (hh s hs)
  have ex := mode_energy k M T t I B D X Y Z d F G kp hM ht hT hI hB hd hx hy hz pd hm hi hf
  rw [← ha] at ex
  have eu : ∀ s ∈ Icc 0 t, energy (H s) (U s) (V s) (W s) ≤ A^2/k^8 := by
    intro s hs
    have r := mode_energy k M T s I B H U V W e P Q kp hM hs.1 (hs.2.trans hT) hI hB
      he' hu hv hw (fun r hr => ph r ⟨hr.1,hr.2.trans hs.2⟩)
      (fun r hr => hn r ⟨hr.1,hr.2.trans hs.2⟩) hj
      (fun r hr => hq r ⟨hr.1,hr.2.trans hs.2⟩)
    rw [← ha] at r
    exact r
  have eg := mode_gap_energy k M T t I B A J δ D H X Y Z U V W d F G P Q hk hM ht hT
    hI hB hA hJ hδ hd hx hy hz hu hv hw pd hm hh hc hg eu hig hfg
  let C := Real.sqrt (Real.exp ((2*M+1)*T)*(I+(B+8*J^2*A^2)*T))
  have c0 : 0 ≤ C := Real.sqrt_nonneg _
  have eg' : energy (D t) (X t-U t) (Y t-V t) (Z t-W t) ≤ (C*δ)^2/k^8 :=
    gap_amplitude (2*M+1) T I (B+8*J^2*A^2) δ k _ (ht.trans hT) hI (by positivity) eg
  have hs : t ∈ Icc 0 t := ⟨ht,le_refl _⟩
  have x := QBIR58.radial_position k (X t) A kp (QBIR58.position_sixth k (D t) (X t) (Y t) (Z t) A kp hA (hp t hs) ex)
  have u := QBIR58.radial_position k (U t) A kp (QBIR58.position_sixth k (H t) (U t) (V t) (W t) A kp hA (hh t hs) (eu t hs))
  have g := QBIR59.radial_difference k (D t) (X t-U t) (Y t-V t) (Z t-W t) C δ kp c0 hδ (hp t hs) eg'
  have ac : A/k^4 ≤ (A+C)/k^4 := div_le_div_of_nonneg_right (by linarith) (by positivity)
  have cc : C/k^4 ≤ (A+C)/k^4 := div_le_div_of_nonneg_right (by linarith) (by positivity)
  refine ⟨x.trans ac,u.trans ac,?_⟩
  rw [← mul_sub]
  calc
    _ ≤ C*δ/k^4 := g
    _ = C/k^4*δ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right cc hδ

/-- FHT total_volterra summation step, for arbitrary scalar radial modes. -/
theorem total_volterra {ι α : Type*} (T : ℝ) (b : ι → ℝ)
    (r : α → ι → ℝ → ℝ) (memory : α → α → ℝ → ℝ)
    (hb : Summable b)
    (cont : ∀ g i, ContinuousOn (r g i) (Icc 0 T))
    (one : ∀ g f t, t ∈ Icc 0 T → ∀ i, Pr (b i) (memory g f t) (r g i t) (r f i t)) :
    (∀ g, ContinuousOn (fun t => ∑' i, r g i t) (Icc 0 T)) ∧
    (∀ g t, t ∈ Icc 0 T → Summable (fun i => r g i t)) ∧
    (∀ g f t, t ∈ Icc 0 T → Pr (∑' i, b i) (memory g f t) (∑' i, r g i t) (∑' i, r f i t)) := by
  refine ⟨?_,?_,?_⟩
  · intro g
    refine continuousOn_tsum (cont g) hb fun i t ht => ?_
    rw [Real.norm_eq_abs]
    exact (one g g t ht i).1
  · intro g t ht
    apply Summable.of_norm_bounded hb
    intro i
    rw [Real.norm_eq_abs]
    exact (one g g t ht i).1
  · intro g f t ht
    exact QBIR52.pr_tsum hb (one g f t ht)

/-- The common radial majorant is summable for integer radial shells. -/
theorem shell_majorant (A : ℝ) : Summable (fun n : ℕ => A/((n : ℝ)+1)^4) := by
  have h : Summable (fun n : ℕ => 1/(n : ℝ)^4) := Real.summable_one_div_nat_pow.mpr (by norm_num)
  have h' := (summable_nat_add_iff 1).2 h
  convert h'.mul_left A using 1
  ext n
  push_cast
  ring

end QBIR71
#print axioms QBIR71.one_volterra
#print axioms QBIR71.total_volterra
#print axioms QBIR71.shell_majorant

namespace QBIR72
open Set QBIR48 QBIR63 QBIR70

-- Actual scalar frequency jets, with no independent jet variables.
theorem frequency_first (a v : ℝ → ℝ) (m k t : ℝ)
    (h : HasDerivAt a (v t) t) :
    HasDerivAt (fun s => k^2+m^2*a s^2) (2*m^2*a t*v t) t := by
  convert ((h.pow 2).const_mul (m^2)).const_add (k^2) using 1; ring

theorem frequency_second (a v w : ℝ → ℝ) (m t : ℝ)
    (h : HasDerivAt a (v t) t) (j : HasDerivAt v (w t) t) :
    HasDerivAt (fun s => 2*m^2*a s*v s) (2*m^2*(v t^2+a t*w t)) t := by
  convert (h.mul j).const_mul (2*m^2) using 1
  all_goals first | (funext s; simp only [Pi.mul_apply]; ring) | ring

theorem frequency_third (a v w u : ℝ → ℝ) (m t : ℝ)
    (h : HasDerivAt a (v t) t) (j : HasDerivAt v (w t) t) (l : HasDerivAt w (u t) t) :
    HasDerivAt (fun s => 2*m^2*(v s^2+a s*w s))
      (2*m^2*(3*v t*w t+a t*u t)) t := by
  convert ((j.pow 2).add (h.mul l)).const_mul (2*m^2) using 1; ring

theorem frequency_fourth (a v w u z : ℝ → ℝ) (m t : ℝ)
    (h : HasDerivAt a (v t) t) (j : HasDerivAt v (w t) t)
    (l : HasDerivAt w (u t) t) (q : HasDerivAt u (z t) t) :
    HasDerivAt (fun s => 2*m^2*(3*v s*w s+a s*u s))
      (2*m^2*(3*w t^2+4*v t*u t+a t*z t)) t := by
  convert (((j.mul l).const_mul 3).add (h.mul q)).const_mul (2*m^2) using 1
  all_goals first | (funext s; simp only [Pi.mul_apply, Pi.add_apply]; ring) | ring

-- Uniform jet control is inherited from geometric jets.
theorem geometric_jets {ι : Type*} {δ : ℝ} (m : ℝ)
    (a b v v' w w' u u' z z' : ι → ℝ) (hd : 0 ≤ δ)
    (ha : UniformPair δ a b) (hv : UniformPair δ v v')
    (hw : UniformPair δ w w') (hu : UniformPair δ u u') (hz : UniformPair δ z z') :
    UniformPair δ (fun i => 2*m^2*a i*v i) (fun i => 2*m^2*b i*v' i) ∧
    UniformPair δ (fun i => 2*m^2*(v i^2+a i*w i)) (fun i => 2*m^2*(v' i^2+b i*w' i)) ∧
    UniformPair δ (fun i => 2*m^2*(3*v i*w i+a i*u i)) (fun i => 2*m^2*(3*v' i*w' i+b i*u' i)) ∧
    UniformPair δ (fun i => 2*m^2*(3*w i^2+4*v i*u i+a i*z i))
      (fun i => 2*m^2*(3*w' i^2+4*v' i*u' i+b i*z' i)) := by
  refine ⟨?_,uniform_scale _ (uniform_add (uniform_square hd hv) (uniform_mul hd ha hw)),?_,?_⟩
  · have p := uniform_scale (2*m^2) (uniform_mul hd ha hv)
    convert p using 1 <;> funext i <;> ring
  · have h := uniform_scale (2*m^2) (uniform_add (uniform_scale 3 (uniform_mul hd hv hw)) (uniform_mul hd ha hu))
    convert h using 1 <;> ext i <;> ring
  · have h := uniform_scale (2*m^2) (uniform_add (uniform_add (uniform_scale 3 (uniform_square hd hw)) (uniform_scale 4 (uniform_mul hd hv hu))) (uniform_mul hd ha hz))
    convert h using 1 <;> ext i <;> ring

theorem geometric_frequency_gap {ι : Type*} {δ : ℝ} (m : ℝ) (k a b : ι → ℝ)
    (hd : 0 ≤ δ) (ha : UniformPair δ a b) :
    ∃ J : ℝ, 0 ≤ J ∧ ∀ i, |(k i^2+m^2*a i^2)-(k i^2+m^2*b i^2)| ≤ J*δ := by
  obtain ⟨J,hJ,h⟩ := uniform_scale (m^2) (uniform_square hd ha)
  refine ⟨J,hJ,fun i => ?_⟩
  rw [show k i^2+m^2*a i^2-(k i^2+m^2*b i^2)=m^2*a i^2-m^2*b i^2 by ring]
  exact (h i).2.2

theorem geometric_frequency_lower (k m a : ℝ) : k^2 ≤ k^2+m^2*a^2 := by
  have h : 0 ≤ m^2*a^2 := by positivity
  linarith

-- Matching trial initial data removes the initial error and its difference.
theorem matched_initial (D A B C P Q R : ℝ) (ha : A=P) (hb : B=Q) (hc : C=R) :
    QBIR69.energy D (A-P) (B-Q) (C-R)=0 := by simp [QBIR69.energy,ha,hb,hc]

theorem matched_initial_pair (D A B C P Q R A' B' C' P' Q' R' : ℝ)
    (ha : A=P) (hb : B=Q) (hc : C=R) (ha' : A'=P') (hb' : B'=Q') (hc' : C'=R') :
    QBIR69.energy D ((A-P)-(A'-P')) ((B-Q)-(B'-Q')) ((C-R)-(C'-R'))=0 := by
  simp [QBIR69.energy,ha,hb,hc,ha',hb',hc']

-- Exact subtraction of trial dynamics, including the sign of the defects.
theorem subtract_covariance (A B C P Q R : ℝ → ℝ) (D t F G : ℝ)
    (ha : HasDerivAt A (2*B t) t) (hb : HasDerivAt B (C t-D*A t) t)
    (hc : HasDerivAt C (-2*D*B t) t) (hp : HasDerivAt P (2*Q t) t)
    (hq : HasDerivAt Q (R t-D*P t-F) t) (hr : HasDerivAt R (-2*D*Q t-G) t) :
    HasDerivAt (fun s => A s-P s) (2*(B t-Q t)) t ∧
    HasDerivAt (fun s => B s-Q s) ((C t-R t)-D*(A t-P t)+F) t ∧
    HasDerivAt (fun s => C s-R s) (-2*D*(B t-Q t)+G) t := by
  refine ⟨?_,?_,?_⟩
  · convert ha.sub hp using 1; ring
  · convert hb.sub hq using 1; ring
  · convert hc.sub hr using 1; ring

-- Trial covariance is positive definite, not merely determinant-normalized.
theorem trial_positive (W U x y : ℝ) (hW : 0 < W) :
    0 ≤ x^2/(2*W)+2*x*y*(-U/(4*W^2))+y^2*(W/2+U^2/(8*W^3)) := by
  have h : x^2/(2*W)+2*x*y*(-U/(4*W^2))+y^2*(W/2+U^2/(8*W^3)) =
      (x-U*y/(2*W))^2/(2*W)+W*y^2/2 := by field_simp [hW.ne']; ring
  rw [h]
  positivity

-- A common initial trial state is determined by the same frequency jets.
theorem trial_common (W U V Z : ℝ) (h : W=V) (j : U=Z) :
    (1/(2*W),-U/(4*W^2),W/2+U^2/(8*W^3)) =
    (1/(2*V),-Z/(4*V^2),V/2+Z^2/(8*V^3)) := by rw [h,j]

end QBIR72

#print axioms QBIR72.frequency_first
#print axioms QBIR72.frequency_second
#print axioms QBIR72.frequency_third
#print axioms QBIR72.frequency_fourth
#print axioms QBIR72.geometric_jets
#print axioms QBIR72.geometric_frequency_gap
#print axioms QBIR72.geometric_frequency_lower
#print axioms QBIR72.matched_initial
#print axioms QBIR72.matched_initial_pair
#print axioms QBIR72.subtract_covariance
#print axioms QBIR72.trial_positive
#print axioms QBIR72.trial_common

namespace QBIR73
open QBIR48 QBIR63 QBIR64

-- Normalized square-root frequency: the denominator stays uniformly away from zero.
theorem root_lower (k W : ℝ) (_hk : 1 ≤ k) (hW : 0 < W)
    (h : k^2/2 ≤ W^2) : k/2 ≤ W := by
  by_contra hn
  have hl : W < k/2 := lt_of_not_ge hn
  have hp := mul_pos (sub_pos.mpr hl) (show 0 < k/2+W by linarith)
  nlinarith [sq_nonneg k]

theorem root_ratio (k W : ℝ) (hk : 1 ≤ k) (hW : k/2 ≤ W) :
    0 ≤ k/W ∧ k/W ≤ 2 := by
  have hp : 0 < W := by linarith
  exact ⟨div_nonneg (by linarith) hp.le,(div_le_iff₀ hp).2 (by linarith)⟩

theorem root_gap (k W V L δ : ℝ) (hk : 1 ≤ k) (hW : k/2 ≤ W)
    (hV : k/2 ≤ V) (hg : |W^2-V^2| ≤ L*δ) :
    |W-V| *k ≤ L*δ := by
  have hp : 0 ≤ W+V := by linarith
  have he : |W^2-V^2| = |W-V| *(W+V) := by
    rw [show W^2-V^2=(W-V)*(W+V) by ring,abs_mul,abs_of_nonneg hp]
  rw [he] at hg
  exact (mul_le_mul_of_nonneg_left (show k ≤ W+V by linarith) (abs_nonneg _)).trans hg

theorem root_ratio_gap (k W V L δ : ℝ) (hk : 1 ≤ k) (hW : k/2 ≤ W)
    (hV : k/2 ≤ V) (hL : 0 ≤ L) (hd : 0 ≤ δ)
    (hg : |W^2-V^2| ≤ L*δ) : |k/W-k/V| ≤ 4*L*δ := by
  have wp : 0 < W := by linarith
  have vp : 0 < V := by linarith
  have kp : 0 ≤ k := by linarith
  have he : k/W-k/V=k*(V-W)/(W*V) := by field_simp [wp.ne',vp.ne']
  rw [he,abs_div,abs_mul,abs_of_nonneg kp,abs_of_pos (mul_pos wp vp),abs_sub_comm V W]
  apply (div_le_iff₀ (mul_pos wp vp)).2
  have h := root_gap k W V L δ hk hW hV hg
  have hv : 1/4 ≤ W*V := by
    have h1 := mul_le_mul hW hV (show 0 ≤ k/2 by linarith) wp.le
    nlinarith [sq_nonneg (k-1)]
  have hj := mul_le_mul_of_nonneg_left hv (show 0 ≤ 4*L*δ by positivity)
  linarith [show k * |W-V|=|W-V| *k by ring]

theorem uniform_root_ratio {ι : Type*} {δ L : ℝ} (k W V : ι → ℝ)
    (hd : 0 ≤ δ) (hL : 0 ≤ L) (hk : ∀ i, 1 ≤ k i)
    (hw : ∀ i, k i/2 ≤ W i) (hv : ∀ i, k i/2 ≤ V i)
    (hg : ∀ i, |W i^2-V i^2| ≤ L*δ) :
    UniformPair δ (fun i => k i/W i) (fun i => k i/V i) := by
  refine ⟨2+4*L,by linarith,fun i => ?_⟩
  obtain ⟨a,b⟩ := root_ratio (k i) (W i) (hk i) (hw i)
  obtain ⟨c,d⟩ := root_ratio (k i) (V i) (hk i) (hv i)
  change Pr (2+4*L) δ (k i/W i) (k i/V i)
  refine ⟨?_,?_,?_⟩
  · rw [abs_of_nonneg a]; linarith
  · rw [abs_of_nonneg c]; linarith
  · exact (root_ratio_gap (k i) (W i) (V i) L δ (hk i) (hw i) (hv i) hL hd (hg i)).trans (by nlinarith)

-- Actual WKB defects, normalized before taking differences.
theorem mixed_normalized (k W R : ℝ) (hW : W ≠ 0) :
    k^5*(R/(2*W))=(1/2)*(k/W)*(k^4*R) := by field_simp [hW]

theorem momentum_normalized (k W U R : ℝ) (hk : k ≠ 0) (hW : W ≠ 0) :
    k^4*(-U/(2*W^2)*R)=(-1/2)*U*(k/W)^2*(1/k^2)*(k^4*R) := by
  field_simp [hk,hW]

theorem uniform_mixed {ι : Type*} {δ : ℝ} (k W V R S : ι → ℝ)
    (hd : 0 ≤ δ) (hw : ∀ i, W i ≠ 0) (hv : ∀ i, V i ≠ 0)
    (h : UniformPair δ (fun i => k i/W i) (fun i => k i/V i))
    (r : UniformPair δ (fun i => k i^4*R i) (fun i => k i^4*S i)) :
    UniformPair δ (fun i => k i^5*(R i/(2*W i))) (fun i => k i^5*(S i/(2*V i))) := by
  have p := uniform_mul hd (uniform_scale (1/2) h) r
  convert p using 1
  · ext i; exact mixed_normalized (k i) (W i) (R i) (hw i)
  · ext i; exact mixed_normalized (k i) (V i) (S i) (hv i)

theorem uniform_momentum {ι : Type*} {δ : ℝ} (k W V U Z R S : ι → ℝ)
    (hd : 0 ≤ δ) (hk : ∀ i, 1 ≤ k i) (hw : ∀ i, W i ≠ 0) (hv : ∀ i, V i ≠ 0)
    (h : UniformPair δ (fun i => k i/W i) (fun i => k i/V i))
    (u : UniformPair δ U Z)
    (r : UniformPair δ (fun i => k i^4*R i) (fun i => k i^4*S i)) :
    UniformPair δ (fun i => k i^4*(-U i/(2*W i^2)*R i))
      (fun i => k i^4*(-Z i/(2*V i^2)*S i)) := by
  have p := uniform_mul hd (uniform_mul hd (uniform_mul hd (uniform_scale (-1/2) u)
    (uniform_square hd h)) (uniform_reciprocal_square k hd hk)) r
  convert p using 1
  · ext i; exact momentum_normalized (k i) (W i) (U i) (R i) (ne_of_gt (lt_of_lt_of_le (by norm_num) (hk i))) (hw i)
  · ext i; exact momentum_normalized (k i) (V i) (Z i) (S i) (ne_of_gt (lt_of_lt_of_le (by norm_num) (hk i))) (hv i)

-- Extract squared forcing bounds without losing ultraviolet powers.
theorem normalized_square_bound (k x A : ℝ) (hk : 0 < k) (hA : 0 ≤ A)
    (h : |k^4*x| ≤ A) : x^2 ≤ A^2/k^8 := by
  have h1 : k^4*|x| ≤ A := by simpa [abs_mul,abs_of_nonneg (show 0 ≤ k^4 by positivity)] using h
  have h2 := mul_le_mul h1 h1 (show 0 ≤ k^4*|x| by positivity) hA
  apply (le_div_iff₀ (pow_pos hk 8)).2
  rw [show x^2*k^8=(k^4*|x|)*(k^4*|x|) by calc
    _ = k^8*x^2 := by ring
    _ = k^8*|x|^2 := by rw [sq_abs]
    _ = _ := by ring]
  simpa only [pow_two] using h2

theorem normalized_mixed_square (k x A : ℝ) (hk : 0 < k) (hA : 0 ≤ A)
    (h : |k^5*x| ≤ A) : k^2*x^2 ≤ A^2/k^8 := by
  have h' : |k^4*(k*x)| ≤ A := by convert h using 1; ring_nf
  have p := normalized_square_bound k (k*x) A hk hA h'
  convert p using 1; ring

theorem forcing_from_normalized (k D F G A C N : ℝ) (hk : 0 < k)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hN : 0 ≤ N) (hD : D ≤ N*k^2)
    (hf : |k^5*F| ≤ A) (hg : |k^4*G| ≤ C) :
    2*D*F^2+G^2 ≤ (2*N*A^2+C^2)/k^8 := by
  have p := normalized_mixed_square k F A hk hA hf
  have q := normalized_square_bound k G C hk hC hg
  have j := mul_le_mul_of_nonneg_right hD (show 0 ≤ 2*F^2 by positivity)
  have l := mul_le_mul_of_nonneg_left p (show 0 ≤ 2*N by positivity)
  calc
    _ ≤ 2*N*(A^2/k^8)+C^2/k^8 := by linarith
    _ = _ := by ring

end QBIR73

#print axioms QBIR73.root_lower
#print axioms QBIR73.root_ratio
#print axioms QBIR73.root_gap
#print axioms QBIR73.root_ratio_gap
#print axioms QBIR73.uniform_root_ratio
#print axioms QBIR73.mixed_normalized
#print axioms QBIR73.momentum_normalized
#print axioms QBIR73.uniform_mixed
#print axioms QBIR73.uniform_momentum
#print axioms QBIR73.normalized_square_bound
#print axioms QBIR73.normalized_mixed_square
#print axioms QBIR73.forcing_from_normalized

namespace QBIR74
open QBIR48 QBIR63 QBIR64 QBIR65 QBIR66 QBIR73

-- Normalize the actual residual, retaining both amplitude and difference.
theorem normalized_residual {ι : Type*} {δ : ℝ}
    (k D H B C a a' b b' z z' c c' e e' : ι → ℝ)
    (hd : 0 ≤ δ) (hk : ∀ i, 1 ≤ k i)
    (hD : ∀ i, (k i)^2/2 ≤ D i) (hH : ∀ i, (k i)^2/2 ≤ H i)
    (hB : ∀ i, (k i)^2/2 ≤ B i) (hC : ∀ i, (k i)^2/2 ≤ C i)
    (hDB : ∀ i, B i = D i+z i/(k i)^2) (hHC : ∀ i, C i = H i+z' i/(k i)^2)
    (ha : UniformPair δ a a') (hb : UniformPair δ b b') (hz : UniformPair δ z z')
    (hc : UniformPair δ c c') (he : UniformPair δ e e')
    (hg : ∃ L : ℝ, 0 ≤ L ∧ ∀ i, |D i-H i| ≤ L*δ)
    (hj : ∃ L : ℝ, 0 ≤ L ∧ ∀ i, |B i-C i| ≤ L*δ) :
    UniformPair δ
      (fun i => (k i)^4*(QBIR35.correction (B i) (a i+c i/(k i)^2) (b i+e i/(k i)^2)-QBIR35.correction (D i) (a i) (b i)))
      (fun i => (k i)^4*(QBIR35.correction (C i) (a' i+c' i/(k i)^2) (b' i+e' i/(k i)^2)-QBIR35.correction (H i) (a' i) (b' i))) := by
  obtain ⟨L,hL,hg⟩ := hg
  obtain ⟨J,hJ,hj⟩ := hj
  have hv := uniform_inverse_frequency k D H hd hL hk hD hH hg
  have hu := uniform_inverse_frequency k B C hd hJ hk hB hC hj
  have hr := uniform_reciprocal_square k hd hk
  obtain ⟨K,hK,h⟩ := uniform_residual hd hr ha hz hc he hb hu hv
  refine ⟨K,hK,fun i => ?_⟩
  have hp : 0 < k i := lt_of_lt_of_le (by norm_num) (hk i)
  have hn : 0 < (k i)^2/2 := by positivity
  have eq1 := QBIR60.residual_factor (k i) (D i) (B i) (a i) (b i) (z i) (c i) (e i)
    hp.ne' (lt_of_lt_of_le hn (hD i)).ne' (lt_of_lt_of_le hn (hB i)).ne' (hDB i)
  have eq2 := QBIR60.residual_factor (k i) (H i) (C i) (a' i) (b' i) (z' i) (c' i) (e' i)
    hp.ne' (lt_of_lt_of_le hn (hH i)).ne' (lt_of_lt_of_le hn (hC i)).ne' (hHC i)
  dsimp only
  rw [eq1,eq2]
  convert h i using 1 <;> ring

-- The reciprocal of k is a bounded common multiplier.
theorem reciprocal_pair {ι : Type*} {δ : ℝ} (k : ι → ℝ)
    (hd : 0 ≤ δ) (hk : ∀ i, 1 ≤ k i) :
    UniformPair δ (fun i => 1/k i) (fun i => 1/k i) := by
  refine ⟨1,by norm_num,fun i => ?_⟩
  have hp : 0 < k i := lt_of_lt_of_le (by norm_num) (hk i)
  have h : 1/k i ≤ 1 := (div_le_iff₀ hp).2 (by simpa using hk i)
  change Pr 1 δ (1/k i) (1/k i)
  unfold Pr
  rw [show |1/k i| = 1/k i by exact abs_of_nonneg (by positivity)]
  exact ⟨h,h,by simpa using hd⟩

-- A derivative of the square root is controlled by the corrected jet.
theorem root_derivative (W B : ℝ → ℝ) (t b : ℝ)
    (hw : HasDerivAt W (deriv W t) t) (hb : HasDerivAt B b t)
    (he : ∀ s, W s^2 = B s) (hp : W t ≠ 0) :
    deriv W t = b/(2*W t) := by
  have h := hw.pow 2
  have hf : W ^ 2 = B := funext he
  rw [hf] at h
  have j := h.unique hb
  norm_num at j
  apply (eq_div_iff (mul_ne_zero (by norm_num) hp)).2
  nlinarith

theorem corrected_first_pair {ι : Type*} {δ : ℝ} (k a a' c c' : ι → ℝ)
    (hd : 0 ≤ δ) (hk : ∀ i, 1 ≤ k i) (ha : UniformPair δ a a')
    (hc : UniformPair δ c c') :
    UniformPair δ (fun i => a i+c i/(k i)^2) (fun i => a' i+c' i/(k i)^2) := by
  simpa only [div_eq_mul_inv,one_mul] using uniform_add ha (uniform_mul hd hc (uniform_reciprocal_square k hd hk))

theorem root_first_pair {ι : Type*} {δ : ℝ} (k W V b c : ι → ℝ)
    (hd : 0 ≤ δ) (hk : ∀ i, 1 ≤ k i) (hw : ∀ i, W i ≠ 0) (hv : ∀ i, V i ≠ 0)
    (h : UniformPair δ (fun i => k i/W i) (fun i => k i/V i)) (j : UniformPair δ b c) :
    UniformPair δ (fun i => b i/(2*W i)) (fun i => c i/(2*V i)) := by
  have p := uniform_mul hd (uniform_mul hd (uniform_scale (1/2) j) h) (reciprocal_pair k hd hk)
  convert p using 1
  · ext i; have hp : k i ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) (hk i)); field_simp [hp,hw i]
  · ext i; have hp : k i ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) (hk i)); field_simp [hp,hv i]

-- Convert the normalized pair to both forcing bounds, including differences.
theorem forcing_pair {ι : Type*} {δ : ℝ} (k D H F P G Q : ι → ℝ) (N : ℝ)
    (hd : 0 ≤ δ) (hk : ∀ i, 0 < k i) (hN : 0 ≤ N)
    (hD : ∀ i, D i ≤ N*(k i)^2) (hH : ∀ i, H i ≤ N*(k i)^2)
    (hf : UniformPair δ (fun i => (k i)^5*F i) (fun i => (k i)^5*P i))
    (hg : UniformPair δ (fun i => (k i)^4*G i) (fun i => (k i)^4*Q i)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i,
      2*D i*(F i)^2+(G i)^2 ≤ B/(k i)^8 ∧
      2*H i*(P i)^2+(Q i)^2 ≤ B/(k i)^8 ∧
      4*D i*(F i-P i)^2+2*(G i-Q i)^2 ≤ B*δ^2/(k i)^8 := by
  obtain ⟨A,hA,hf⟩ := hf
  obtain ⟨C,hC,hg⟩ := hg
  let B := 2*N*A^2+C^2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨2*B,by positivity,fun i => ?_⟩
  have p := forcing_from_normalized (k i) (D i) (F i) (G i) A C N (hk i) hA hC hN (hD i) (hf i).1 (hg i).1
  have q := forcing_from_normalized (k i) (H i) (P i) (Q i) A C N (hk i) hA hC hN (hH i) (hf i).2.1 (hg i).2.1
  have f : |(k i)^5*(F i-P i)| ≤ A*δ := by rw [mul_sub]; exact (hf i).2.2
  have g : |(k i)^4*(G i-Q i)| ≤ C*δ := by rw [mul_sub]; exact (hg i).2.2
  have r := forcing_from_normalized (k i) (D i) (F i-P i) (G i-Q i) (A*δ) (C*δ) N (hk i) (by positivity) (by positivity) hN (hD i) f g
  have hle : B/(k i)^8 ≤ (2*B)/(k i)^8 := div_le_div_of_nonneg_right (by linarith) (by positivity)
  refine ⟨p.trans hle,q.trans hle,?_⟩
  calc
    _ = 2*(2*D i*(F i-P i)^2+(G i-Q i)^2) := by ring
    _ ≤ 2*((2*N*(A*δ)^2+(C*δ)^2)/(k i)^8) := mul_le_mul_of_nonneg_left r (by norm_num)
    _ = _ := by dsimp [B]; ring

-- Geometric frequency upper bound for the weighted covariance energy.
theorem frequency_upper (k m a A : ℝ) (hk : 1 ≤ k) (ha : |a| ≤ A) :
    k^2+m^2*a^2 ≤ (1+m^2*A^2)*k^2 := by
  have hA : 0 ≤ A := (abs_nonneg a).trans ha
  have h := mul_le_mul ha ha (abs_nonneg a) hA
  rw [← pow_two, sq_abs, ← pow_two] at h
  have j := mul_le_mul_of_nonneg_left h (sq_nonneg m)
  have q : 1 ≤ k^2 := by nlinarith [sq_nonneg (k-1)]
  have r := mul_le_mul_of_nonneg_left q (show 0 ≤ m^2*A^2 by positivity)
  nlinarith

-- Geometric derivative bound, with no frequency-dependent constant.
theorem frequency_derivative_bound (k m a v A V : ℝ) (hk : 1 ≤ k)
    (ha : |a| ≤ A) (hv : |v| ≤ V) :
    |2*m^2*a*v| ≤ (2*m^2*A*V)*(k^2+m^2*a^2) := by
  have hA := (abs_nonneg a).trans ha
  have hV := (abs_nonneg v).trans hv
  have h := mul_le_mul ha hv (abs_nonneg v) hA
  have j := mul_le_mul_of_nonneg_left h (show 0 ≤ 2*m^2 by positivity)
  have q : 1 ≤ k^2+m^2*a^2 := by nlinarith [sq_nonneg (k-1), show 0 ≤ m^2*a^2 by positivity]
  have r := mul_le_mul_of_nonneg_left q (show 0 ≤ 2*m^2*A*V by positivity)
  rw [abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ 2*m^2 by positivity)]
  nlinarith

-- On a common ultraviolet tail the two geometric frequencies are comparable.
theorem frequency_comparison (k m a b A : ℝ) (ha : |a| ≤ A)
    (hk : m^2*A^2 ≤ k^2) : k^2+m^2*a^2 ≤ 2*(k^2+m^2*b^2) := by
  have hA := (abs_nonneg a).trans ha
  have h := mul_le_mul ha ha (abs_nonneg a) hA
  rw [← pow_two,sq_abs,← pow_two] at h
  have j := mul_le_mul_of_nonneg_left h (sq_nonneg m)
  nlinarith [show 0 ≤ m^2*b^2 by positivity]

-- The actual WKB residual is the difference of the two correction levels.
theorem residual_identity (D B a b W U V : ℝ) (hW : W ≠ 0)
    (hB : B=W^2) (ha : a=2*W*U) (hb : b=2*U^2+2*W*V) :
    D-W^2-V/(2*W)+3*U^2/(4*W^2)=D-B+QBIR35.correction B a b := by
  rw [hB,ha,hb]
  unfold QBIR35.correction
  field_simp [hW]
  ring

end QBIR74
#print axioms QBIR74.normalized_residual
#print axioms QBIR74.reciprocal_pair
#print axioms QBIR74.root_derivative
#print axioms QBIR74.corrected_first_pair
#print axioms QBIR74.root_first_pair
#print axioms QBIR74.forcing_pair
#print axioms QBIR74.frequency_upper
#print axioms QBIR74.frequency_derivative_bound
#print axioms QBIR74.frequency_comparison
#print axioms QBIR74.residual_identity

namespace QBIR75FHT
open Set Filter Topology QBIR48
open scoped BigOperators Topology

theorem abs_sub_add (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  rw [sub_eq_add_neg, ← abs_neg b]
  exact abs_add_le _ _

theorem memory_fixed_point {A : (ℝ → ℝ) → Prop} {F : (ℝ → ℝ) → ℝ → ℝ} {g0 : ℝ → ℝ} {R : ℝ}
    (hR : 0 ≤ R) (h0 : A g0) (hF : ∀ g, A g → A (F g))
    (hA : ∀ g, A g → Continuous g ∧ ∀ t, 0 ≤ t → |g t| ≤ R)
    (past : ∀ g, A g → ∀ t, t ≤ 0 → g t = g0 t)
    (lim : ∀ (s : ℕ → ℝ → ℝ) (g : ℝ → ℝ), (∀ n, A (s n)) → Continuous g →
      (∀ t, Tendsto (fun n => s n t) atTop (𝓝 (g t))) → A g)
    (lip : ∀ T : ℝ, 0 ≤ T → ∃ L : ℝ, 0 ≤ L ∧ ∀ g f, A g → A f → ∀ D δ : ℝ → ℝ, D 0 = 0 →
      (∀ t, HasDerivAt D (δ t) t) → (∀ t, 0 ≤ t → 0 ≤ δ t) → ∀ t ∈ Icc 0 T,
      (∀ r ∈ Icc 0 t, |g r - f r| ≤ δ r) → |F g t - F f t| ≤ L * D t) :
    ∃ g, A g ∧ F g = g := by
  obtain ⟨s, s0, sS⟩ : ∃ s : ℕ → ℝ → ℝ, s 0 = g0 ∧ ∀ n, s (n + 1) = F (s n) :=
    ⟨fun n => F^[n] g0, rfl, fun n => Function.iterate_succ_apply' F n g0⟩
  have sA : ∀ n, A (s n) := by
    intro n
    induction n with
    | zero =>
      rw [s0]
      exact h0
    | succ n ih =>
      rw [sS]
      exact hF _ ih
  -- the differences are bounded by the exponential series
  have dp : ∀ (c : ℝ) (n : ℕ) (t : ℝ), HasDerivAt
      (fun r : ℝ => c * (r ^ (n + 1) / ((n + 1).factorial : ℝ))) (c * (t ^ n / (n.factorial : ℝ)))
      t := by
    intro c n t
    have h1 : HasDerivAt (fun r : ℝ => r ^ (n + 1)) (((n + 1 : ℕ) : ℝ) * t ^ n) t := by
      have h := hasDerivAt_pow (n + 1) t
      exact h
    refine ((h1.div_const ((n + 1).factorial : ℝ)).const_mul c).congr_deriv ?_

    have n0 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)
    have e : ((n + 1).factorial : ℝ) = ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    rw [e, mul_div_mul_left _ _ n0]
  have diff : ∀ T : ℝ, 0 ≤ T → ∃ L : ℝ, 0 ≤ L ∧ (∀ (n : ℕ), ∀ t ∈ Icc 0 T,
      |s (n + 1) t - s n t| ≤ 2 * R * L ^ n * (t ^ n / (n.factorial : ℝ))) := by
    intro T hT
    obtain ⟨L, L0, hL⟩ := lip T hT
    refine ⟨L, L0, fun n => ?_⟩
    induction n with
    | zero =>
      intro t ht
      have a1 := (hA _ (sA (0 + 1))).2 t ht.1
      have a2 := (hA _ (sA 0)).2 t ht.1
      have a3 := abs_sub_add (s (0 + 1) t) (s 0 t)
      rw [pow_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one, mul_one]
      linarith
    | succ n ih =>
      intro t ht
      have h := hL (s (n + 1)) (s n) (sA _) (sA _)
        (fun r : ℝ => 2 * R * L ^ n * (r ^ (n + 1) / ((n + 1).factorial : ℝ)))
        (fun r : ℝ => 2 * R * L ^ n * (r ^ n / (n.factorial : ℝ)))
        (by

          rw [zero_pow (Nat.succ_ne_zero n), zero_div, mul_zero])
        (dp (2 * R * L ^ n) n)
        (fun r hr => mul_nonneg (mul_nonneg (by linarith) (pow_nonneg L0 n))
          (div_nonneg (pow_nonneg hr n) (Nat.cast_nonneg _))) t ht
        (fun r hr => ih r ⟨hr.1, hr.2.trans ht.2⟩)
      rw [← sS, ← sS] at h
      refine h.trans (le_of_eq ?_)

      ring
  -- uniform convergence on bounded intervals
  have tail : ∀ T : ℝ, 0 ≤ T → ∃ u : ℕ → ℝ, Summable u ∧ ∀ n, ∀ t ∈ Icc 0 T,
      |s (n + 1) t - s n t| ≤ u n := by
    intro T hT
    obtain ⟨L, L0, hL⟩ := diff T hT
    refine ⟨fun n => 2 * R * ((L * T) ^ n / (n.factorial : ℝ)),
      (Real.summable_pow_div_factorial (L * T)).mul_left (2 * R), fun n t ht => ?_⟩
    refine (hL n t ht).trans ?_

    have p1 := pow_le_pow_left₀ ht.1 ht.2 n
    have p2 := mul_le_mul_of_nonneg_left p1 (pow_nonneg L0 n)
    have f0 : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos n)
    have e1 : 2 * R * L ^ n * (t ^ n / (n.factorial : ℝ)) =
        2 * R * (L ^ n * t ^ n / (n.factorial : ℝ)) := by ring
    rw [e1]; dsimp only; rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right p2 f0.le) (by linarith)
  have conv : ∀ t : ℝ, ∃ y : ℝ, Tendsto (fun n => s n t) atTop (𝓝 y) := by
    intro t
    rcases le_total t 0 with ht | ht
    · refine ⟨g0 t, tendsto_const_nhds.congr fun n => ?_⟩
      exact (past _ (sA n) t ht).symm
    · obtain ⟨u, hu, hb⟩ := tail t ht
      refine cauchySeq_tendsto_of_complete (cauchySeq_of_dist_le_of_summable u (fun n => ?_) hu)
      rw [dist_comm, Real.dist_eq]
      exact hb n t ⟨ht, le_refl _⟩
  choose g hg using conv
  have close : ∀ T : ℝ, 0 ≤ T → ∃ u : ℕ → ℝ, Summable u ∧ (∀ n, ∀ t ∈ Icc 0 T,
      |s n t - g t| ≤ ∑' m, u (n + m)) := by
    intro T hT
    obtain ⟨u, hu, hb⟩ := tail T hT
    refine ⟨u, hu, fun n t ht => ?_⟩
    have h := dist_le_tsum_of_dist_le_of_tendsto u (fun n => by
      rw [dist_comm, Real.dist_eq]
      exact hb n t ht) hu (hg t) n
    rw [Real.dist_eq] at h
    exact h
  have small : ∀ u : ℕ → ℝ, Summable u → Tendsto (fun n => ∑' m, u (n + m)) atTop (𝓝 0) := by
    intro u _
    have h := tendsto_sum_nat_add u
    refine h.congr fun n => ?_
    exact tsum_congr fun m => by rw [add_comm]
  have cont : Continuous g := by
    refine continuous_iff_continuousAt.2 fun t => ?_
    obtain ⟨T, hT⟩ : ∃ T : ℝ, T = |t| + 1 := ⟨_, rfl⟩
    have T0 : 0 ≤ T := by linarith [abs_nonneg t]
    obtain ⟨u, hu, hb⟩ := close T T0
    have ct : ContinuousOn g (Iic T) := by
      refine TendstoUniformlyOn.continuousOn (F := fun n t => s n t) (p := atTop) ?_
        (Filter.Eventually.of_forall fun n => (hA _ (sA n)).1.continuousOn).frequently
      refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
      have ev := (tendsto_order.1 (small u hu)).2 ε hε
      filter_upwards [ev] with n hn r hr
      rcases le_total r 0 with hr0 | hr0
      · have e1 : s n r = g0 r := past _ (sA n) r hr0
        have e2 : g r = g0 r := tendsto_nhds_unique (hg r)
          (tendsto_const_nhds.congr fun n => (past _ (sA n) r hr0).symm)
        rw [e1, e2, dist_self]
        exact hε
      · rw [dist_comm, Real.dist_eq]
        exact lt_of_le_of_lt (hb n r ⟨hr0, hr⟩) hn
    exact ct.continuousAt (Iic_mem_nhds (by linarith [le_abs_self t]))
  have gA : A g := lim s g sA cont hg
  refine ⟨g, gA, funext fun t => ?_⟩
  rcases le_total t 0 with ht | ht
  · rw [past _ (hF g gA) t ht, past _ gA t ht]
  · obtain ⟨L, L0, hL⟩ := lip t ht
    obtain ⟨u, hu, hb⟩ := close t ht
    have tt : t ∈ Icc 0 t := ⟨ht, le_refl _⟩
    have step : ∀ n, |s (n + 1) t - F g t| ≤ L * ((∑' m, u (n + m)) * t) := by
      intro n
      rw [sS]
      have c0 : 0 ≤ ∑' m, u (n + m) := (abs_nonneg _).trans (hb n t tt)
      refine hL (s n) g (sA n) gA (fun r : ℝ => (∑' m, u (n + m)) * r)
        (fun _ : ℝ => ∑' m, u (n + m)) (mul_zero _) (fun r => ?_) (fun _ _ => c0) t tt (hb n)
      have h := (hasDerivAt_id' r).const_mul (∑' m, u (n + m))
      rw [mul_one] at h
      exact h
    have z : Tendsto (fun n => L * ((∑' m, u (n + m)) * t)) atTop (𝓝 0) := by
      have h := ((small u hu).mul_const t).const_mul L
      rw [zero_mul, mul_zero] at h
      exact h
    have l1 : Tendsto (fun n => s (n + 1) t - F g t) atTop (𝓝 0) :=
      squeeze_zero_norm (fun n => by rw [Real.norm_eq_abs]; exact step n) z
    have l2 : Tendsto (fun n => s (n + 1) t - F g t) atTop (𝓝 (g t - F g t)) :=
      ((tendsto_add_atTop_iff_nat 1).2 (hg t)).sub_const (F g t)
    have e := tendsto_nhds_unique l1 l2
    linarith

/-- **Uniqueness on every interval.** Two solutions of the equation with memory that start with the
same past agree. -/
theorem memory_unique {A : (ℝ → ℝ) → Prop} {F : (ℝ → ℝ) → ℝ → ℝ} {R T L : ℝ} (hR : 0 ≤ R)
    (L0 : 0 ≤ L) (hA : ∀ g, A g → ∀ t, 0 ≤ t → |g t| ≤ R)
    (hL : ∀ g f, A g → A f → ∀ D δ : ℝ → ℝ, D 0 = 0 → (∀ t, HasDerivAt D (δ t) t) →
      (∀ t, 0 ≤ t → 0 ≤ δ t) → ∀ t ∈ Icc 0 T, (∀ r ∈ Icc 0 t, |g r - f r| ≤ δ r) →
        |F g t - F f t| ≤ L * D t) {g f : ℝ → ℝ} (hg : A g) (hf : A f)
    (eg : ∀ t ∈ Icc 0 T, F g t = g t) (ef : ∀ t ∈ Icc 0 T, F f t = f t) :
    ∀ t ∈ Icc 0 T, g t = f t := by
  have dp : ∀ (c : ℝ) (n : ℕ) (t : ℝ), HasDerivAt
      (fun r : ℝ => c * (r ^ (n + 1) / ((n + 1).factorial : ℝ))) (c * (t ^ n / (n.factorial : ℝ)))
      t := by
    intro c n t
    have h1 : HasDerivAt (fun r : ℝ => r ^ (n + 1)) (((n + 1 : ℕ) : ℝ) * t ^ n) t := by
      have h := hasDerivAt_pow (n + 1) t
      exact h
    refine ((h1.div_const ((n + 1).factorial : ℝ)).const_mul c).congr_deriv ?_

    have n0 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)
    have e : ((n + 1).factorial : ℝ) = ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    rw [e, mul_div_mul_left _ _ n0]
  have it : ∀ n : ℕ, ∀ t ∈ Icc 0 T, |g t - f t| ≤ 2 * R * L ^ n * (t ^ n / (n.factorial : ℝ)) := by
    intro n
    induction n with
    | zero =>
      intro t ht
      have a1 := hA g hg t ht.1
      have a2 := hA f hf t ht.1
      have a3 := abs_sub_add (g t) (f t)
      rw [pow_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one, mul_one]
      linarith
    | succ n ih =>
      intro t ht
      have h := hL g f hg hf
        (fun r : ℝ => 2 * R * L ^ n * (r ^ (n + 1) / ((n + 1).factorial : ℝ)))
        (fun r : ℝ => 2 * R * L ^ n * (r ^ n / (n.factorial : ℝ)))
        (by

          rw [zero_pow (Nat.succ_ne_zero n), zero_div, mul_zero])
        (dp (2 * R * L ^ n) n)
        (fun r hr => mul_nonneg (mul_nonneg (by linarith) (pow_nonneg L0 n))
          (div_nonneg (pow_nonneg hr n) (Nat.cast_nonneg _))) t ht
        (fun r hr => ih r ⟨hr.1, hr.2.trans ht.2⟩)
      rw [eg t ht, ef t ht] at h
      refine h.trans (le_of_eq ?_)

      ring
  intro t ht
  have z : Tendsto (fun n : ℕ => 2 * R * ((L * t) ^ n / (n.factorial : ℝ))) atTop (𝓝 0) := by
    have h := (Real.summable_pow_div_factorial (L * t)).tendsto_atTop_zero.const_mul (2 * R)
    rw [mul_zero] at h
    exact h
  have b : ∀ n : ℕ, |g t - f t| ≤ 2 * R * ((L * t) ^ n / (n.factorial : ℝ)) := by
    intro n
    refine (it n t ht).trans (le_of_eq ?_)
    rw [mul_pow]
    ring
  have h := ge_of_tendsto z (Filter.Eventually.of_forall b)
  have h2 := abs_eq_zero.1 (le_antisymm h (abs_nonneg _))
  linarith


/-- A point: scale factor, its first and second derivative, and the energy of all modes. -/
abbrev Quad := ℝ × ℝ × ℝ × ℝ

/-- Two points that are bounded by K and differ by at most K d in every coordinate. -/
def Near (K d : ℝ) (u v : Quad) : Prop :=
  Pr K d u.1 v.1 ∧ Pr K d u.2.1 v.2.1 ∧ Pr K d u.2.2.1 v.2.2.1 ∧ Pr K d u.2.2.2 v.2.2.2

/-- Bounded and Lipschitz on the points of size K. -/
def LL (K : ℝ) (f : Quad → ℝ) : Prop :=
  ∃ L : ℝ, ∀ d, 0 ≤ d → ∀ u v, Near K d u v → Pr L d (f u) (f v)

theorem ll_const (K r : ℝ) : LL K fun _ => r := ⟨|r|, fun _ hd _ _ _ => pr_const hd r⟩

theorem ll_add {K : ℝ} {f g : Quad → ℝ} (hf : LL K f) (hg : LL K g) :
    LL K fun u => f u + g u := by
  obtain ⟨L, h⟩ := hf
  obtain ⟨L2, h2⟩ := hg
  exact ⟨L + L2, fun d hd u v n => pr_add (h d hd u v n) (h2 d hd u v n)⟩

theorem ll_neg {K : ℝ} {f : Quad → ℝ} (hf : LL K f) : LL K fun u => -f u := by
  obtain ⟨L, h⟩ := hf
  exact ⟨L, fun d hd u v n => pr_neg (h d hd u v n)⟩

theorem ll_mul {K : ℝ} {f g : Quad → ℝ} (hf : LL K f) (hg : LL K g) :
    LL K fun u => f u * g u := by
  obtain ⟨L, h⟩ := hf
  obtain ⟨L2, h2⟩ := hg
  exact ⟨2 * (L * L2), fun d hd u v n => pr_mul hd (h d hd u v n) (h2 d hd u v n)⟩

theorem ll_inv {K b : ℝ} {f : Quad → ℝ} (hb : 0 < b) (hl : ∀ u, b ≤ f u) (hf : LL K f) :
    LL K fun u => (f u)⁻¹ := by
  obtain ⟨L, h⟩ := hf
  exact ⟨b⁻¹ + b⁻¹ * b⁻¹ * L, fun d hd u v n => pr_inv hd hb (hl u) (hl v) (h d hd u v n)⟩

theorem ll_log {K b : ℝ} {f : Quad → ℝ} (hb : 0 < b) (hl : ∀ u, b ≤ f u) (hf : LL K f) :
    LL K fun u => Real.log (f u) := by
  obtain ⟨L, h⟩ := hf
  exact ⟨L + b⁻¹ + b⁻¹ * L, fun d hd u v n => pr_log hd hb (hl u) (hl v) (h d hd u v n)⟩

theorem ll_max {K b : ℝ} {f : Quad → ℝ} (hb : 0 < b) (hf : LL K f) :
    LL K fun u => max b (f u) := by
  obtain ⟨L, h⟩ := hf
  have one : ∀ {x : ℝ}, |x| ≤ L → |max b x| ≤ b + L := by
    intro x hx
    have h0 := (abs_nonneg x).trans hx
    rw [abs_of_nonneg (hb.le.trans (le_max_left b x))]
    exact max_le (by linarith) (by linarith [le_abs_self x])
  refine ⟨b + L, fun d hd u v n => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h d hd u v n
  refine ⟨one h1, one h2, ?_⟩
  change |max b (f u) - max b (f v)| ≤ (b + L) * d
  have m := abs_max_sub_max_le_abs (f u) (f v) b
  rw [max_comm (f u), max_comm (f v)] at m
  have p := mul_nonneg hb.le hd
  have e : (b + L) * d = b * d + L * d := by ring
  rw [e]
  linarith


def num (a a1 a2 a3 : ℝ) : ℝ := 36 * a * a1 * a3 - 72 * a1 ^ 2 * a2 - 18 * a * a2 ^ 2

noncomputable def tp (α C0 C1 C2 C4 E1 E2 η : ℝ) (u : Quad) : ℝ :=
  (36 * α)⁻¹ * (max η u.1 * max η u.1 * (max η u.2.1)⁻¹) *
      (C0 + C1 * max η u.1 + C2 * (max η u.1 * max η u.1) +
        C4 * (max η u.1 * max η u.1 * (max η u.1 * max η u.1)) +
        (E1 * (max η u.2.1 * max η u.2.1) +
          E2 * (max η u.1 * max η u.1 * (max η u.1 * max η u.1))) * Real.log (max η u.1) +
        u.2.2.2 + -(max η u.2.1 * max η u.2.1)) +
    2 * (max η u.2.1 * u.2.2.1 * (max η u.1)⁻¹) + 2⁻¹ * (u.2.2.1 * u.2.2.1 * (max η u.2.1)⁻¹)

theorem tp_lip {α C0 C1 C2 C4 E1 E2 η : ℝ} (hη : 0 < η) (K : ℝ) :
    LL K (tp α C0 C1 C2 C4 E1 E2 η) := by
  have a0 : LL K fun u : Quad => u.1 := ⟨K, fun _ _ _ _ n => n.1⟩
  have p0 : LL K fun u : Quad => u.2.1 := ⟨K, fun _ _ _ _ n => n.2.1⟩
  have q : LL K fun u : Quad => u.2.2.1 := ⟨K, fun _ _ _ _ n => n.2.2.1⟩
  have w : LL K fun u : Quad => u.2.2.2 := ⟨K, fun _ _ _ _ n => n.2.2.2⟩
  have a := ll_max hη a0
  have p := ll_max hη p0
  have ia := ll_inv hη (fun u : Quad => le_max_left η u.1) a
  have ip := ll_inv hη (fun u : Quad => le_max_left η u.2.1) p
  have la := ll_log hη (fun u : Quad => le_max_left η u.1) a
  have a2 := ll_mul a a
  have a4 := ll_mul a2 a2
  have p2 := ll_mul p p
  have s1 := ll_add (ll_add (ll_add (ll_const K C0) (ll_mul (ll_const K C1) a))
    (ll_mul (ll_const K C2) a2)) (ll_mul (ll_const K C4) a4)
  have s2 := ll_mul (ll_add (ll_mul (ll_const K E1) p2) (ll_mul (ll_const K E2) a4)) la
  have s := ll_add (ll_add (ll_add s1 s2) w) (ll_neg p2)
  have t1 := ll_mul (ll_mul (ll_const K (36 * α)⁻¹) (ll_mul a2 ip)) s
  have t2 := ll_mul (ll_const K 2) (ll_mul (ll_mul p q) ia)
  have t3 := ll_mul (ll_const K 2⁻¹) (ll_mul (ll_mul q q) ip)
  exact ll_add (ll_add t1 t2) t3

theorem tp_continuousOn {α C0 C1 C2 C4 E1 E2 η : ℝ} (hη : 0 < η) {a p q w : ℝ → ℝ} {s : Set ℝ}
    (ha : ContinuousOn a s) (hp : ContinuousOn p s) (hq : ContinuousOn q s)
    (hw : ContinuousOn w s) :
    ContinuousOn (fun t => tp α C0 C1 C2 C4 E1 E2 η (a t, p t, q t, w t)) s := by
  have k : ∀ r : ℝ, ContinuousOn (fun _ : ℝ => r) s := fun r => continuousOn_const
  have mx : Continuous fun r : ℝ => max η r := continuous_const.max continuous_id
  have a1 : ContinuousOn (fun t => max η (a t)) s := mx.comp_continuousOn ha
  have p1 : ContinuousOn (fun t => max η (p t)) s := mx.comp_continuousOn hp
  have a0 : ∀ t ∈ s, max η (a t) ≠ 0 := fun t _ => (lt_of_lt_of_le hη (le_max_left _ _)).ne'
  have p0 : ∀ t ∈ s, max η (p t) ≠ 0 := fun t _ => (lt_of_lt_of_le hη (le_max_left _ _)).ne'
  have ia := a1.inv₀ a0
  have ip := p1.inv₀ p0
  have la := a1.log a0
  have a2 := a1.mul a1
  have a4 := a2.mul a2
  have p2 := p1.mul p1
  have s1 := (((k C0).add ((k C1).mul a1)).add ((k C2).mul a2)).add ((k C4).mul a4)
  have s2 := (((k E1).mul p2).add ((k E2).mul a4)).mul la
  have t1 := ((k (36 * α)⁻¹).mul (a2.mul ip)).mul (((s1.add s2).add hw).add p2.neg)
  have t2 := (k 2).mul ((p1.mul hq).mul ia)
  have t3 := (k 2⁻¹).mul ((hq.mul hq).mul ip)
  exact (t1.add t2).add t3

/-- **The equation for the third derivative is the Friedmann equation**, as long as the scale factor
and its derivative are at least η. -/
theorem tp_iff {α C0 C1 C2 C4 E1 E2 η a p q r W : ℝ} (hα : α ≠ 0) (hη : 0 < η) (ha : η ≤ a)
    (hp : η ≤ p) :
    r = tp α C0 C1 C2 C4 E1 E2 η (a, p, q, W) ↔
      p ^ 2 + α * (num a p q r / a ^ 3) = C0 + C1 * a + C2 * a ^ 2 + C4 * a ^ 4 +
        (E1 * p ^ 2 + E2 * a ^ 4) * Real.log a + W := by
  have a0 : a ≠ 0 := (lt_of_lt_of_le hη ha).ne'
  have p0 : p ≠ 0 := (lt_of_lt_of_le hη hp).ne'
  have a3 : a ^ 3 ≠ 0 := pow_ne_zero 3 a0
  have ea := mul_inv_cancel₀ a0
  have ep := mul_inv_cancel₀ p0
  have eα : 36 * α * (36 * α)⁻¹ = 1 := mul_inv_cancel₀ (mul_ne_zero (by norm_num) hα)
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = C0 + C1 * a + C2 * a ^ 2 + C4 * a ^ 4 +
      (E1 * p ^ 2 + E2 * a ^ 4) * Real.log a + W := ⟨_, rfl⟩
  have et : tp α C0 C1 C2 C4 E1 E2 η (a, p, q, W) =
      (36 * α)⁻¹ * (a * a * p⁻¹) * (S - p ^ 2) + 2 * (p * q * a⁻¹) + 2⁻¹ * (q * q * p⁻¹) := by
    have e1 : max η a = a := max_eq_right ha
    have e2 : max η p = p := max_eq_right hp
    unfold tp
    rw [hS, e1, e2]
    ring
  rw [et, ← hS]
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = a⁻¹ := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = p⁻¹ := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = (36 * α)⁻¹ := ⟨_, rfl⟩
  rw [← hA] at ea ⊢
  rw [← hP] at ep ⊢
  rw [← hB] at eα ⊢
  have key : α * num a p q r - (S - p ^ 2) * a ^ 3 = 36 * α * (a * p) *
      (r - (B * (a * a * P) * (S - p ^ 2) + 2 * (p * q * A) + 2⁻¹ * (q * q * P))) := by
    unfold num
    linear_combination (a ^ 3 * (S - p ^ 2) * (p * P)) * eα + (a ^ 3 * (S - p ^ 2) +
      18 * α * a * q ^ 2) * ep + 72 * α * p ^ 2 * q * ea
  have n0 : 36 * α * (a * p) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hα) (mul_ne_zero a0 p0)
  constructor
  · intro h
    rw [h, sub_self, mul_zero] at key
    rw [← h] at key
    have h2 : α * (num a p q r / a ^ 3) = S - p ^ 2 := by
      rw [← mul_div_assoc, div_eq_iff a3]
      linarith
    linarith
  · intro h
    have h2 : α * num a p q r = (S - p ^ 2) * a ^ 3 := by
      have h3 : α * (num a p q r / a ^ 3) = S - p ^ 2 := by linarith
      rw [← mul_div_assoc, div_eq_iff a3] at h3
      exact h3
    rw [h2, sub_self] at key
    have h4 := (mul_eq_zero.1 key.symm).resolve_left n0
    linarith


end QBIR75FHT
#print axioms QBIR75FHT.memory_fixed_point
#print axioms QBIR75FHT.memory_unique
#print axioms QBIR75FHT.ll_const
#print axioms QBIR75FHT.ll_add
#print axioms QBIR75FHT.ll_neg
#print axioms QBIR75FHT.ll_mul
#print axioms QBIR75FHT.ll_inv
#print axioms QBIR75FHT.ll_log
#print axioms QBIR75FHT.ll_max
#print axioms QBIR75FHT.tp_lip
#print axioms QBIR75FHT.tp_continuousOn
#print axioms QBIR75FHT.tp_iff

#print axioms QBIR75FHT.abs_sub_add


/- FHT original lines 120879–121084; namespace and dependency adaptation. -/
namespace QBIR76N194RestFixedPoint

set_option maxHeartbeats 1000000

theorem ball_fixed_point {X : Type*} [NormedAddCommGroup X] [CompleteSpace X] (T : X → X)
    {r q : ℝ} (hr : 0 ≤ r) (hq0 : 0 ≤ q) (hq : q < 1)
    (hmaps : ∀ u, ‖u‖ ≤ r → ‖T u‖ ≤ r)
    (hlip : ∀ u v, ‖u‖ ≤ r → ‖v‖ ≤ r → ‖T u - T v‖ ≤ q * ‖u - v‖) :
    ∃ u, ‖u‖ ≤ r ∧ T u = u ∧ ∀ v, ‖v‖ ≤ r → T v = v → v = u := by
  have hcl : IsClosed (Metric.closedBall (0 : X) r) := Metric.isClosed_closedBall
  have : CompleteSpace (Metric.closedBall (0 : X) r) :=
    completeSpace_coe_iff_isComplete.2 hcl.isComplete
  have hmem : ∀ u : X, u ∈ Metric.closedBall (0 : X) r ↔ ‖u‖ ≤ r := fun u => mem_closedBall_zero_iff
  have : Nonempty (Metric.closedBall (0 : X) r) := ⟨⟨0, (hmem 0).2 (by rw [norm_zero]; exact hr)⟩⟩
  let Φ : Metric.closedBall (0 : X) r → Metric.closedBall (0 : X) r :=
    fun x => ⟨T x.1, (hmem _).2 (hmaps x.1 ((hmem _).1 x.2))⟩
  have hΦ : ∀ x y, dist (Φ x) (Φ y) ≤ q * dist x y := by
    intro x y
    show dist (T x.1) (T y.1) ≤ q * dist x.1 y.1
    rw [dist_eq_norm, dist_eq_norm]
    exact hlip x.1 y.1 ((hmem _).1 x.2) ((hmem _).1 y.2)
  obtain ⟨x, hx, huniq, -⟩ := QBI.contraction_fixed_point Φ hq0 hq hΦ
  refine ⟨x.1, (hmem _).1 x.2, congrArg Subtype.val hx, ?_⟩
  intro v hv hTv
  have hfix : Φ ⟨v, (hmem v).2 hv⟩ = ⟨v, (hmem v).2 hv⟩ := Subtype.ext hTv
  exact congrArg Subtype.val (huniq _ hfix)

theorem fixed_point_dep {X : Type*} [NormedAddCommGroup X] (T T' : X → X) {r q δ : ℝ}
    (hq : q < 1) (hlip : ∀ u v, ‖u‖ ≤ r → ‖v‖ ≤ r → ‖T u - T v‖ ≤ q * ‖u - v‖)
    {u u' : X} (hu : ‖u‖ ≤ r) (hu' : ‖u'‖ ≤ r) (hTu : T u = u) (hTu' : T' u' = u')
    (hδ : ‖T u' - T' u'‖ ≤ δ) : ‖u - u'‖ ≤ δ / (1 - q) := by
  have e : u - u' = (T u - T u') + (T u' - T' u') := by
    rw [hTu, hTu']
    abel
  have h1 : ‖u - u'‖ ≤ q * ‖u - u'‖ + δ := by
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [← e]
    have h2 := hlip u u' hu hu'
    linarith
  rw [le_div_iff₀ (by linarith)]
  have e2 : ‖u - u'‖ * (1 - q) = ‖u - u'‖ - q * ‖u - u'‖ := by ring
  rw [e2]
  linarith

theorem sqrt_lip {m x y : ℝ} (hm : 0 < m) (hx : m ^ 2 ≤ x) (hy : m ^ 2 ≤ y) :
    |Real.sqrt x - Real.sqrt y| ≤ |x - y| / (2 * m) := by
  have hsx : m ≤ Real.sqrt x := by
    calc m = Real.sqrt (m ^ 2) := (Real.sqrt_sq hm.le).symm
      _ ≤ Real.sqrt x := Real.sqrt_le_sqrt hx
  have hsy : m ≤ Real.sqrt y := by
    calc m = Real.sqrt (m ^ 2) := (Real.sqrt_sq hm.le).symm
      _ ≤ Real.sqrt y := Real.sqrt_le_sqrt hy
  have hx0 : 0 ≤ x := le_trans (sq_nonneg m) hx
  have hy0 : 0 ≤ y := le_trans (sq_nonneg m) hy
  have e : x - y = (Real.sqrt x - Real.sqrt y) * (Real.sqrt x + Real.sqrt y) := by
    have h1 := Real.sq_sqrt hx0
    have h2 := Real.sq_sqrt hy0
    linear_combination -h1 + h2
  have hpos : 0 < Real.sqrt x + Real.sqrt y := by linarith
  rw [le_div_iff₀ (by linarith), e, abs_mul, abs_of_pos hpos]
  exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)

theorem sqrt_ge {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 13 / 50) : 24 / 25 ≤ Real.sqrt (1 - p ^ 2) := by
  have hpp : p * p ≤ 13 / 50 * (13 / 50) := mul_le_mul hp hp hp0 (by norm_num)
  have h1 : (24 / 25 : ℝ) ^ 2 ≤ 1 - p ^ 2 := by
    have e : (24 / 25 : ℝ) ^ 2 = 576 / 625 := by norm_num
    rw [e, sq p]
    linarith
  calc (24 / 25 : ℝ) = Real.sqrt ((24 / 25) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
    _ ≤ Real.sqrt (1 - p ^ 2) := Real.sqrt_le_sqrt h1

theorem contraction_const {μ p : ℝ} (_hμ0 : 0 ≤ μ) (hμ : μ ≤ 1 / 8) (hp0 : 0 ≤ p)
    (hp : p ≤ 13 / 50) : 2 * μ * p / Real.sqrt (1 - p ^ 2) ≤ 7 / 100 := by
  have hs := sqrt_ge hp0 hp
  have hspos : 0 < Real.sqrt (1 - p ^ 2) := by linarith
  rw [div_le_iff₀ hspos]
  have h1 : μ * p ≤ 1 / 8 * (13 / 50) := mul_le_mul hμ hp hp0 (by norm_num)
  have h2 : 7 / 100 * (24 / 25) ≤ 7 / 100 * Real.sqrt (1 - p ^ 2) :=
    mul_le_mul_of_nonneg_left hs (by norm_num)
  have e : 2 * μ * p = 2 * (μ * p) := by ring
  rw [e]
  linarith

/-- The scalar majorant map. -/
noncomputable def maj (μ p : ℝ) : ℝ := 2 * μ * (2 - Real.sqrt (1 - p ^ 2))

theorem majorant_mono {μ p p' : ℝ} (hμ0 : 0 ≤ μ) (hp0 : 0 ≤ p) (hpp : p ≤ p') :
    maj μ p ≤ maj μ p' := by
  unfold maj
  have hsq : p ^ 2 ≤ p' ^ 2 := pow_le_pow_left₀ hp0 hpp 2
  have hs : Real.sqrt (1 - p' ^ 2) ≤ Real.sqrt (1 - p ^ 2) := Real.sqrt_le_sqrt (by linarith)
  have h2 : 2 - Real.sqrt (1 - p ^ 2) ≤ 2 - Real.sqrt (1 - p' ^ 2) := by linarith
  exact mul_le_mul_of_nonneg_left h2 (by linarith)

theorem maj_range {μ p : ℝ} (hμ0 : 0 ≤ μ) (hμ : μ ≤ 1 / 8) (hp0 : 0 ≤ p) (hp : p ≤ 13 / 50) :
    0 ≤ maj μ p ∧ maj μ p ≤ 13 / 50 := by
  unfold maj
  have hs := sqrt_ge hp0 hp
  have hs1 : Real.sqrt (1 - p ^ 2) ≤ 1 := by
    have h2 : 1 - p ^ 2 ≤ 1 := by
      have := sq_nonneg p
      linarith
    calc Real.sqrt (1 - p ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt h2
      _ = 1 := Real.sqrt_one
  constructor
  · exact mul_nonneg (by linarith) (by linarith)
  · have h3 : 2 - Real.sqrt (1 - p ^ 2) ≤ 26 / 25 := by linarith
    have h4 := mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ 2 * μ)
    linarith

theorem iterate_bound {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ : μ ≤ 1 / 8) (n : ℕ) :
    0 ≤ (maj μ)^[n] 0 ∧ (maj μ)^[n] 0 ≤ 13 / 50 := by
  induction n with
  | zero =>
    show (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 13 / 50
    constructor <;> norm_num
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact maj_range hμ0 hμ ih.1 ih.2

theorem iterate_mono {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ : μ ≤ 1 / 8) (n : ℕ) :
    (maj μ)^[n] 0 ≤ (maj μ)^[n + 1] 0 := by
  induction n with
  | zero =>
    show (0 : ℝ) ≤ maj μ 0
    exact (maj_range hμ0 hμ (le_refl 0) (by norm_num)).1
  | succ n ih =>
    rw [Function.iterate_succ_apply' (maj μ) n, Function.iterate_succ_apply' (maj μ) (n + 1)]
    exact majorant_mono hμ0 (iterate_bound hμ0 hμ n).1 ih

theorem norm_pow_le {A : Type*} [NormedRing A] [NormOneClass A] {x : A} {μ : ℝ} (hx : ‖x‖ ≤ μ)
    (n : ℕ) : ‖x ^ n‖ ≤ μ ^ n := by
  have hμ : 0 ≤ μ := le_trans (norm_nonneg x) hx
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    calc ‖x ^ n * x‖ ≤ ‖x ^ n‖ * ‖x‖ := norm_mul_le _ _
      _ ≤ μ ^ n * μ := mul_le_mul ih hx (norm_nonneg _) (pow_nonneg hμ n)

theorem pow_sub_le {A : Type*} [NormedRing A] [NormOneClass A] {x y : A} {μ : ℝ}
    (hx : ‖x‖ ≤ μ) (hy : ‖y‖ ≤ μ) (n : ℕ) :
    ‖x ^ (n + 1) - y ^ (n + 1)‖ ≤ ((n : ℝ) + 1) * μ ^ n * ‖x - y‖ := by
  have hμ : 0 ≤ μ := le_trans (norm_nonneg x) hx
  induction n with
  | zero => simp
  | succ n ih =>
    have e : x ^ (n + 1 + 1) - y ^ (n + 1 + 1) = x ^ (n + 1) * (x - y) + (x ^ (n + 1) - y ^ (n + 1)) * y := by
      rw [pow_succ x (n + 1), pow_succ y (n + 1), mul_sub, sub_mul]
      abel
    rw [e]
    have h1 : ‖x ^ (n + 1) * (x - y)‖ ≤ μ ^ (n + 1) * ‖x - y‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_pow_le hx (n + 1)) (norm_nonneg _))
    have h2 : ‖(x ^ (n + 1) - y ^ (n + 1)) * y‖ ≤ ((n : ℝ) + 1) * μ ^ n * ‖x - y‖ * μ :=
      (norm_mul_le _ _).trans (mul_le_mul ih hy (norm_nonneg _)
        (mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hμ n)) (norm_nonneg _)))
    have e2 : ((n : ℝ) + 1) * μ ^ n * ‖x - y‖ * μ = ((n : ℝ) + 1) * μ ^ (n + 1) * ‖x - y‖ := by
      rw [pow_succ]
      ring
    rw [e2] at h2
    have e3 : (((n + 1 : ℕ) : ℝ) + 1) * μ ^ (n + 1) * ‖x - y‖ =
        μ ^ (n + 1) * ‖x - y‖ + ((n : ℝ) + 1) * μ ^ (n + 1) * ‖x - y‖ := by
      push_cast
      ring
    rw [e3]
    exact (norm_add_le _ _).trans (add_le_add h1 h2)

theorem succ_le_two_pow (n : ℕ) : (n : ℝ) + 1 ≤ 2 ^ (n + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h1 : (1 : ℝ) ≤ 2 ^ (n + 1) := one_le_pow₀ (by norm_num)
    rw [pow_succ]
    push_cast
    linarith

theorem majorant_lip_term {μ : ℝ} (hμ : 0 ≤ μ) (n : ℕ) :
    ((n : ℝ) + 1) * μ ^ n * μ ≤ (2 * μ) ^ (n + 1) := by
  rw [mul_pow, mul_assoc, ← pow_succ]
  exact mul_le_mul_of_nonneg_right (succ_le_two_pow n) (pow_nonneg hμ _)

theorem lip_constant {c μ : ℝ} (_hc : 0 < c) (hμ : 0 < μ) :
    15 / c ^ 3 * (2 * μ) ^ 3 / μ = 120 / c ^ 3 * μ ^ 2 := by
  rw [div_eq_iff hμ.ne']
  ring

theorem remainder_constant {t : ℝ} (ht : 1 ≤ t) :
    33 / 10 * t ^ 3 + 65 / 10 * t ^ 2 + 2 / 10 * t + 4 * t ≤ 15 * t ^ 3 := by
  have h0 : 0 ≤ t := by linarith
  have h1 : t * 1 ≤ t * t := mul_le_mul_of_nonneg_left ht h0
  have h2 : t ^ 2 * 1 ≤ t ^ 2 * t := mul_le_mul_of_nonneg_left ht (sq_nonneg t)
  linarith

theorem mode_sum_bound {X : Type*} [NormedAddCommGroup X] [CompleteSpace X] (r : ℕ → X)
    (a : ℕ → ℝ) (ha : Summable a) (hr : ∀ n, ‖r n‖ ≤ a n) :
    Summable r ∧ ‖∑' n, r n‖ ≤ ∑' n, a n := by
  have hn : Summable fun n => ‖r n‖ := Summable.of_nonneg_of_le (fun n => norm_nonneg _) hr ha
  exact ⟨Summable.of_norm_bounded ha hr,
    (norm_tsum_le_tsum_norm hn).trans (Summable.tsum_le_tsum hr hn ha)⟩

end QBIR76N194RestFixedPoint
#print axioms QBIR76N194RestFixedPoint.ball_fixed_point
#print axioms QBIR76N194RestFixedPoint.fixed_point_dep
#print axioms QBIR76N194RestFixedPoint.sqrt_lip
#print axioms QBIR76N194RestFixedPoint.sqrt_ge
#print axioms QBIR76N194RestFixedPoint.contraction_const
#print axioms QBIR76N194RestFixedPoint.majorant_mono
#print axioms QBIR76N194RestFixedPoint.maj_range
#print axioms QBIR76N194RestFixedPoint.iterate_bound
#print axioms QBIR76N194RestFixedPoint.iterate_mono
#print axioms QBIR76N194RestFixedPoint.norm_pow_le
#print axioms QBIR76N194RestFixedPoint.pow_sub_le
#print axioms QBIR76N194RestFixedPoint.succ_le_two_pow
#print axioms QBIR76N194RestFixedPoint.majorant_lip_term
#print axioms QBIR76N194RestFixedPoint.lip_constant
#print axioms QBIR76N194RestFixedPoint.remainder_constant
#print axioms QBIR76N194RestFixedPoint.mode_sum_bound


/- FHT original lines 121112–121237; namespace and dependency adaptation. -/
namespace QBIR76N198GravRemainder

set_option maxHeartbeats 1000000

section Remainder

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y]

/-- The Taylor remainder of `F` at `x₀` after the linear part `L`. -/
def rem (F : X → Y) (x₀ : X) (L : X →L[ℝ] Y) (h : X) : Y := F (x₀ + h) - F x₀ - L h

theorem remainder_zero (F : X → Y) (x₀ : X) (L : X →L[ℝ] Y) : rem F x₀ L 0 = 0 := by
  unfold rem
  rw [add_zero, sub_self, map_zero, sub_zero]

theorem remainder_hasFDeriv (F : X → Y) (F' : X → X →L[ℝ] Y) (x₀ : X) (L : X →L[ℝ] Y) (h : X)
    (hF : HasFDerivAt F (F' (x₀ + h)) (x₀ + h)) :
    HasFDerivAt (rem F x₀ L) (F' (x₀ + h) - L) h := by
  have h1 : HasFDerivAt (fun y : X => x₀ + y) (ContinuousLinearMap.id ℝ X) h :=
    (hasFDerivAt_id h).const_add x₀
  have h2 : HasFDerivAt (fun y : X => F (x₀ + y)) ((F' (x₀ + h)).comp (ContinuousLinearMap.id ℝ X)) h := by
    have h0 : HasFDerivAt F (F' (x₀ + h)) ((fun y : X => x₀ + y) h) := hF
    exact h0.comp h h1
  rw [ContinuousLinearMap.comp_id] at h2
  have h3 := (h2.sub_const (F x₀)).sub L.hasFDerivAt
  exact h3

theorem remainder_lip (F : X → Y) (F' : X → X →L[ℝ] Y) (x₀ : X) (L : X →L[ℝ] Y) {ρ M : ℝ}
    (hM : 0 ≤ M) (hF : ∀ h : X, ‖h‖ ≤ ρ → HasFDerivAt F (F' (x₀ + h)) (x₀ + h))
    (hD : ∀ h : X, ‖h‖ ≤ ρ → ‖F' (x₀ + h) - L‖ ≤ M * ‖h‖) (h h' : X) (hh : ‖h‖ ≤ ρ)
    (hh' : ‖h'‖ ≤ ρ) : ‖rem F x₀ L h - rem F x₀ L h'‖ ≤ M * ρ * ‖h - h'‖ := by
  have hmem : ∀ y : X, y ∈ Metric.closedBall (0 : X) ρ ↔ ‖y‖ ≤ ρ := fun y => mem_closedBall_zero_iff
  have hder : ∀ y ∈ Metric.closedBall (0 : X) ρ,
      HasFDerivWithinAt (rem F x₀ L) (F' (x₀ + y) - L) (Metric.closedBall (0 : X) ρ) y :=
    fun y hy => (remainder_hasFDeriv F F' x₀ L y (hF y ((hmem y).1 hy))).hasFDerivWithinAt
  have hbound : ∀ y ∈ Metric.closedBall (0 : X) ρ, ‖F' (x₀ + y) - L‖ ≤ M * ρ := by
    intro y hy
    exact (hD y ((hmem y).1 hy)).trans (mul_le_mul_of_nonneg_left ((hmem y).1 hy) hM)
  exact (convex_closedBall (0 : X) ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le hder hbound
    ((hmem h').2 hh') ((hmem h).2 hh)

omit [NormedSpace ℝ X] [NormedSpace ℝ Y] in
theorem lip_add (N₁ N₂ : X → Y) {ρ ℓ₁ ℓ₂ : ℝ}
    (h₁ : ∀ x x', ‖x‖ ≤ ρ → ‖x'‖ ≤ ρ → ‖N₁ x - N₁ x'‖ ≤ ℓ₁ * ‖x - x'‖)
    (h₂ : ∀ x x', ‖x‖ ≤ ρ → ‖x'‖ ≤ ρ → ‖N₂ x - N₂ x'‖ ≤ ℓ₂ * ‖x - x'‖) (x x' : X)
    (hx : ‖x‖ ≤ ρ) (hx' : ‖x'‖ ≤ ρ) :
    ‖(N₁ x + N₂ x) - (N₁ x' + N₂ x')‖ ≤ (ℓ₁ + ℓ₂) * ‖x - x'‖ := by
  have e : (N₁ x + N₂ x) - (N₁ x' + N₂ x') = (N₁ x - N₁ x') + (N₂ x - N₂ x') := by abel
  rw [e, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h₁ x x' hx hx') (h₂ x x' hx hx'))

/-- The matter part `κ m R[m (a₀ + h)]` inherits the Lipschitz bound `120 c⁻³ μ²` of N194 with
    `μ = m (A₀ + ρ)`; the constant is `120 κ c⁻³ (A₀ + ρ)² m⁴`. -/
theorem matter_lip (Rm : X → Y) (a₀ : X) {c κ m A₀ ρ : ℝ} (hκ : 0 ≤ κ) (hm : 0 ≤ m)
    (ha₀ : ‖a₀‖ ≤ A₀)
    (hR : ∀ M M' : X, ‖M‖ ≤ m * (A₀ + ρ) → ‖M'‖ ≤ m * (A₀ + ρ) →
      ‖Rm M - Rm M'‖ ≤ 120 / c ^ 3 * (m * (A₀ + ρ)) ^ 2 * ‖M - M'‖)
    (h h' : X) (hh : ‖h‖ ≤ ρ) (hh' : ‖h'‖ ≤ ρ) :
    ‖(κ * m) • Rm (m • (a₀ + h)) - (κ * m) • Rm (m • (a₀ + h'))‖ ≤
      120 * κ / c ^ 3 * (A₀ + ρ) ^ 2 * m ^ 4 * ‖h - h'‖ := by
  have hb : ∀ y : X, ‖y‖ ≤ ρ → ‖m • (a₀ + y)‖ ≤ m * (A₀ + ρ) := by
    intro y hy
    rw [norm_smul, Real.norm_of_nonneg hm]
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ha₀ hy)) hm
  have hd : m • (a₀ + h) - m • (a₀ + h') = m • (h - h') := by
    rw [← smul_sub]
    congr 1
    abel
  have h1 := hR _ _ (hb h hh) (hb h' hh')
  rw [hd, norm_smul, Real.norm_of_nonneg hm] at h1
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (mul_nonneg hκ hm)]
  have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hκ hm)
  have e : κ * m * (120 / c ^ 3 * (m * (A₀ + ρ)) ^ 2 * (m * ‖h - h'‖)) =
      120 * κ / c ^ 3 * (A₀ + ρ) ^ 2 * m ^ 4 * ‖h - h'‖ := by ring
  rw [e] at h2
  exact h2

end Remainder

section Inverse

variable {R : Type*} [NormedRing R] [CompleteSpace R]

omit [CompleteSpace R] in
theorem geom_inv_le (t : R) (ht : ‖t‖ ≤ 1 / 2) (h1 : ‖(1 : R)‖ ≤ 1) :
    ‖∑' n : ℕ, t ^ n‖ ≤ 2 := by
  have hlt : ‖t‖ < 1 := by linarith
  have h := tsum_geometric_le_of_norm_lt_one t hlt
  have hpos : 0 < 1 - ‖t‖ := by linarith
  have h2 : (1 - ‖t‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hpos (by norm_num)]
    have e : (2 : ℝ)⁻¹ = 1 / 2 := by norm_num
    rw [e]
    linarith
  linarith

theorem unit_perturb (a ainv h : R) (hl : ainv * a = 1) (hr : a * ainv = 1) {α : ℝ}
    (hα : ‖ainv‖ ≤ α) (hh : α * ‖h‖ ≤ 1 / 2) (h1 : ‖(1 : R)‖ ≤ 1) :
    ∃ b : R, b * (a + h) = 1 ∧ (a + h) * b = 1 ∧ ‖b‖ ≤ 2 * α := by
  have ht : ‖-(ainv * h)‖ ≤ 1 / 2 := by
    rw [norm_neg]
    have hm := norm_mul_le ainv h
    have h2 : ‖ainv‖ * ‖h‖ ≤ α * ‖h‖ := mul_le_mul_of_nonneg_right hα (norm_nonneg h)
    linarith
  have hlt : ‖-(ainv * h)‖ < 1 := by linarith
  let u := Units.oneSub (-(ainv * h)) hlt
  have hu : (u : R) = 1 + ainv * h := by
    show 1 - -(ainv * h) = 1 + ainv * h
    rw [sub_neg_eq_add]
  have hfac : a + h = a * (u : R) := by
    rw [hu, mul_add, mul_one, ← mul_assoc, hr, one_mul]
  refine ⟨(↑u⁻¹ : R) * ainv, ?_, ?_, ?_⟩
  · rw [hfac, mul_assoc, ← mul_assoc ainv, hl, one_mul, Units.inv_mul]
  · rw [hfac, mul_assoc, ← mul_assoc (u : R), Units.mul_inv, one_mul, hr]
  · have hinv : ‖(↑u⁻¹ : R)‖ ≤ 2 := geom_inv_le (-(ainv * h)) ht h1
    have hα0 : 0 ≤ α := le_trans (norm_nonneg _) hα
    calc ‖(↑u⁻¹ : R) * ainv‖ ≤ ‖(↑u⁻¹ : R)‖ * ‖ainv‖ := norm_mul_le _ _
      _ ≤ 2 * α := mul_le_mul hinv hα (norm_nonneg _) (by norm_num)

end Inverse

end QBIR76N198GravRemainder
#print axioms QBIR76N198GravRemainder.remainder_zero
#print axioms QBIR76N198GravRemainder.remainder_hasFDeriv
#print axioms QBIR76N198GravRemainder.remainder_lip
#print axioms QBIR76N198GravRemainder.lip_add
#print axioms QBIR76N198GravRemainder.matter_lip
#print axioms QBIR76N198GravRemainder.geom_inv_le
#print axioms QBIR76N198GravRemainder.unit_perturb


/- FHT original lines 121260–121396; namespace and dependency adaptation. -/
namespace QBIR76N198bGravSmooth

set_option maxHeartbeats 1000000

open Filter Topology

section Lip

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y]

omit [NormedSpace ℝ X] in
theorem norm_shift (x₀ h : X) : ‖(x₀ + h) - x₀‖ = ‖h‖ := by
  have e : (x₀ + h) - x₀ = h := by abel
  rw [e]

theorem deriv_lip {F : X → Y} {x₀ : X} {U : Set X} (hU : U ∈ 𝓝 x₀)
    (hF : ∀ y ∈ U, ContDiffAt ℝ 2 F y) :
    ∃ ρ : ℝ, ρ > 0 ∧ ∃ M : ℝ, M ≥ 0 ∧ ∀ h : X, ‖h‖ ≤ ρ →
      HasFDerivAt F (fderiv ℝ F (x₀ + h)) (x₀ + h) ∧
        ‖fderiv ℝ F (x₀ + h) - fderiv ℝ F x₀‖ ≤ M * ‖h‖ := by
  have h12 : (1 : WithTop ℕ∞) + 1 ≤ 2 := by
    first
      | exact one_add_one_eq_two.le

  have h1 : ContDiffAt ℝ 1 (fderiv ℝ F) x₀ :=
    (hF x₀ (mem_of_mem_nhds hU)).fderiv_right h12
  obtain ⟨K, t, ht, hK⟩ := h1.exists_lipschitzOnWith
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem ht hU)
  refine ⟨ε / 2, half_pos hε, K, K.coe_nonneg, fun h hh => ?_⟩
  have hin : x₀ + h ∈ Metric.ball x₀ ε := by
    rw [Metric.mem_ball, dist_eq_norm, norm_shift]
    linarith
  have hy := hball hin
  have hx₀ : x₀ ∈ t := (hball (Metric.mem_ball_self hε)).1
  refine ⟨((hF _ hy.2).differentiableAt two_ne_zero).hasFDerivAt, ?_⟩
  have hd := hK.dist_le_mul (x₀ + h) hy.1 x₀ hx₀
  rw [dist_eq_norm, dist_eq_norm, norm_shift] at hd
  exact hd

theorem remainder_small {F : X → Y} {x₀ : X} {U : Set X} (hU : U ∈ 𝓝 x₀)
    (hF : ∀ y ∈ U, ContDiffAt ℝ 2 F y) :
    ∃ ρ : ℝ, ρ > 0 ∧ ∃ M : ℝ, M ≥ 0 ∧ ∀ ρ' : ℝ, ρ' ≤ ρ → ∀ h h' : X, ‖h‖ ≤ ρ' → ‖h'‖ ≤ ρ' →
      ‖QBIR76N198GravRemainder.rem F x₀ (fderiv ℝ F x₀) h -
          QBIR76N198GravRemainder.rem F x₀ (fderiv ℝ F x₀) h'‖ ≤ M * ρ' * ‖h - h'‖ := by
  obtain ⟨ρ, hρ, M, hM, hD⟩ := deriv_lip hU hF
  refine ⟨ρ, hρ, M, hM, fun ρ' hρ' h h' hh hh' => ?_⟩
  exact QBIR76N198GravRemainder.remainder_lip F (fderiv ℝ F) x₀ (fderiv ℝ F x₀) hM
    (fun y hy => (hD y (hy.trans hρ')).1) (fun y hy => (hD y (hy.trans hρ')).2) h h' hh hh'

end Lip

section Grav

variable {X R : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedCommRing R]
  [NormedAlgebra ℝ R] [CompleteSpace R]

/-- The coefficient `p(a, a') = 2 - 4c(a'² + K a²) a⁻⁴`, with `ai` standing for `a⁻¹`. -/
def pcoef (c K : ℝ) (a a1 ai : R) : R := 2 - (4 * c) • ((a1 ^ 2 + K • a ^ 2) * ai ^ 4)

/-- The term `G(a, a')` of the paper (§12.1), with `ai` standing for `a⁻¹`. -/
def gcoef (c K B A : ℝ) (a a1 ai : R) : R :=
  (2 * K) • a - (4 * c * K) • ((a1 ^ 2 + K • a ^ 2) * ai ^ 3) +
    (4 * c) • ((a1 ^ 2 + K • a ^ 2) ^ 2 * ai ^ 5) - (4 * B) • a ^ 3 - algebraMap ℝ R A

/-- The gravitational part `E(a) = p a'' + G` of the self-consistent equation. -/
noncomputable def egrav (c K B A : ℝ) (J0 J1 J2 : X →L[ℝ] R) (x : X) : R :=
  pcoef c K (J0 x) (J1 x) (Ring.inverse (J0 x)) * J2 x +
    gcoef c K B A (J0 x) (J1 x) (Ring.inverse (J0 x))

variable {n : WithTop ℕ∞} {x : X}

omit [CompleteSpace R] in
theorem pcoef_smooth (c K : ℝ) {f g k : X → R} (hf : ContDiffAt ℝ n f x)
    (hg : ContDiffAt ℝ n g x) (hk : ContDiffAt ℝ n k x) :
    ContDiffAt ℝ n (fun y => pcoef c K (f y) (g y) (k y)) x := by
  unfold pcoef
  exact contDiffAt_const.sub ((((hg.pow 2).add ((hf.pow 2).const_smul K)).mul (hk.pow 4)).const_smul
    (4 * c))

omit [CompleteSpace R] in
theorem gcoef_smooth (c K B A : ℝ) {f g k : X → R} (hf : ContDiffAt ℝ n f x)
    (hg : ContDiffAt ℝ n g x) (hk : ContDiffAt ℝ n k x) :
    ContDiffAt ℝ n (fun y => gcoef c K B A (f y) (g y) (k y)) x := by
  unfold gcoef
  have hq : ContDiffAt ℝ n (fun y => g y ^ 2 + K • f y ^ 2) x := (hg.pow 2).add ((hf.pow 2).const_smul K)
  have h1 : ContDiffAt ℝ n (fun y => (2 * K) • f y) x := hf.const_smul (2 * K)
  have h2 : ContDiffAt ℝ n (fun y => (4 * c * K) • ((g y ^ 2 + K • f y ^ 2) * k y ^ 3)) x :=
    (hq.mul (hk.pow 3)).const_smul (4 * c * K)
  have h3 : ContDiffAt ℝ n (fun y => (4 * c) • ((g y ^ 2 + K • f y ^ 2) ^ 2 * k y ^ 5)) x :=
    ((hq.pow 2).mul (hk.pow 5)).const_smul (4 * c)
  have h4 : ContDiffAt ℝ n (fun y => (4 * B) • f y ^ 3) x := (hf.pow 3).const_smul (4 * B)
  exact (((h1.sub h2).add h3).sub h4).sub contDiffAt_const

theorem inverse_smooth (J0 : X →L[ℝ] R) (hx : IsUnit (J0 x)) :
    ContDiffAt ℝ n (fun y => Ring.inverse (J0 y)) x := by
  obtain ⟨u, hu⟩ := hx
  have h : ContDiffAt ℝ n (Ring.inverse : R → R) (J0 x) := by
    rw [← hu]
    exact contDiffAt_ringInverse (𝕜 := ℝ) (n := n) u
  exact h.comp x J0.contDiff.contDiffAt

theorem egrav_smooth (c K B A : ℝ) (J0 J1 J2 : X →L[ℝ] R) (hx : IsUnit (J0 x)) :
    ContDiffAt ℝ n (egrav c K B A J0 J1 J2) x := by
  have hf : ContDiffAt ℝ n (fun y => J0 y) x := J0.contDiff.contDiffAt
  have hg : ContDiffAt ℝ n (fun y => J1 y) x := J1.contDiff.contDiffAt
  have h2 : ContDiffAt ℝ n (fun y => J2 y) x := J2.contDiff.contDiffAt
  have hk := inverse_smooth (n := n) J0 hx
  have hp := (pcoef_smooth c K hf hg hk).mul h2
  have hG := gcoef_smooth c K B A hf hg hk
  show ContDiffAt ℝ n (fun y : X => pcoef c K (J0 y) (J1 y) (Ring.inverse (J0 y)) * J2 y +
    gcoef c K B A (J0 y) (J1 y) (Ring.inverse (J0 y))) x
  exact hp.add hG

theorem unit_nhds (J0 : X →L[ℝ] R) {x₀ : X} (hx₀ : IsUnit (J0 x₀)) :
    {y : X | IsUnit (J0 y)} ∈ 𝓝 x₀ :=
  (Units.isOpen.preimage J0.continuous).mem_nhds hx₀

/-- The hypothesis `K_G ρ` of the closure theorem for the gravitational remainder
    `N(h) = E(x₀+h) - E(x₀) - E'(x₀) h`: it vanishes at `0` and is `M ρ'`-Lipschitz on every
    ball of radius `ρ' ≤ ρ`, as soon as `a₀ = J0 x₀` is invertible. -/
theorem grav_remainder (c K B A : ℝ) (J0 J1 J2 : X →L[ℝ] R) {x₀ : X} (hx₀ : IsUnit (J0 x₀)) :
    QBIR76N198GravRemainder.rem (egrav c K B A J0 J1 J2) x₀
        (fderiv ℝ (egrav c K B A J0 J1 J2) x₀) 0 = 0 ∧
    ∃ ρ : ℝ, ρ > 0 ∧ ∃ M : ℝ, M ≥ 0 ∧ ∀ ρ' : ℝ, ρ' ≤ ρ → ∀ h h' : X, ‖h‖ ≤ ρ' → ‖h'‖ ≤ ρ' →
      ‖QBIR76N198GravRemainder.rem (egrav c K B A J0 J1 J2) x₀
            (fderiv ℝ (egrav c K B A J0 J1 J2) x₀) h -
          QBIR76N198GravRemainder.rem (egrav c K B A J0 J1 J2) x₀
            (fderiv ℝ (egrav c K B A J0 J1 J2) x₀) h'‖ ≤ M * ρ' * ‖h - h'‖ :=
  ⟨QBIR76N198GravRemainder.remainder_zero _ _ _,
    remainder_small (unit_nhds J0 hx₀) (fun _ hy => egrav_smooth c K B A J0 J1 J2 hy)⟩

end Grav

end QBIR76N198bGravSmooth
#print axioms QBIR76N198bGravSmooth.norm_shift
#print axioms QBIR76N198bGravSmooth.deriv_lip
#print axioms QBIR76N198bGravSmooth.remainder_small
#print axioms QBIR76N198bGravSmooth.pcoef_smooth
#print axioms QBIR76N198bGravSmooth.gcoef_smooth
#print axioms QBIR76N198bGravSmooth.inverse_smooth
#print axioms QBIR76N198bGravSmooth.egrav_smooth
#print axioms QBIR76N198bGravSmooth.unit_nhds
#print axioms QBIR76N198bGravSmooth.grav_remainder


/- FHT original lines 121415–121477; namespace and dependency adaptation. -/
namespace QBIR76N197cFrozenInverse

set_option maxHeartbeats 1000000

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

omit [CompleteSpace X] in
theorem small_norm {ε β : ℝ} (F : X →L[ℝ] X) (hε : 0 ≤ ε) (hF : ‖F‖ ≤ β) (hεβ : ε * β ≤ 1 / 2) :
    ‖-(ε • F)‖ ≤ 1 / 2 := by
  rw [norm_neg, norm_smul, Real.norm_of_nonneg hε]
  exact (mul_le_mul_of_nonneg_left hF hε).trans hεβ

theorem neumann_unit {ε β : ℝ} (F : X →L[ℝ] X) (hε : 0 ≤ ε) (hF : ‖F‖ ≤ β)
    (hεβ : ε * β ≤ 1 / 2) :
    ∃ u : (X →L[ℝ] X)ˣ, (u : X →L[ℝ] X) = 1 + ε • F ∧ ‖(↑u⁻¹ : X →L[ℝ] X)‖ ≤ 2 := by
  have ht := small_norm F hε hF hεβ
  have hlt : ‖-(ε • F)‖ < 1 := by linarith
  refine ⟨Units.oneSub (-(ε • F)) hlt, ?_, ?_⟩
  · show 1 - -(ε • F) = 1 + ε • F
    rw [sub_neg_eq_add]
  · exact QBIR76N198GravRemainder.geom_inv_le (-(ε • F)) ht ContinuousLinearMap.norm_id_le

theorem two_sided (W V V' : X →L[ℝ] X) (F₁ F₂ : X →L[ℝ] X) {ε β : ℝ} (hε : 0 ≤ ε)
    (hF₁ : ‖F₁‖ ≤ β) (hF₂ : ‖F₂‖ ≤ β) (hεβ : ε * β ≤ 1 / 2) (hR : W * V = 1 + ε • F₁)
    (hL : V' * W = 1 + ε • F₂) :
    ∃ Winv : X →L[ℝ] X, W * Winv = 1 ∧ Winv * W = 1 ∧ ‖Winv‖ ≤ 2 * ‖V‖ := by
  obtain ⟨u, hu, hu2⟩ := neumann_unit F₁ hε hF₁ hεβ
  obtain ⟨u', hu', -⟩ := neumann_unit F₂ hε hF₂ hεβ
  have hright : W * (V * ↑u⁻¹) = 1 := by
    rw [← mul_assoc, hR, ← hu, Units.mul_inv]
  have hleft : (↑u'⁻¹ * V') * W = 1 := by
    rw [mul_assoc, hL, ← hu', Units.inv_mul]
  have heq : ↑u'⁻¹ * V' = V * ↑u⁻¹ := by
    calc ↑u'⁻¹ * V' = (↑u'⁻¹ * V') * (W * (V * ↑u⁻¹)) := by rw [hright, mul_one]
      _ = ((↑u'⁻¹ * V') * W) * (V * ↑u⁻¹) := (mul_assoc _ _ _).symm
      _ = V * ↑u⁻¹ := by rw [hleft, one_mul]
  refine ⟨V * ↑u⁻¹, hright, ?_, ?_⟩
  · rw [← heq]
    exact hleft
  · calc ‖V * ↑u⁻¹‖ ≤ ‖V‖ * ‖(↑u⁻¹ : X →L[ℝ] X)‖ := norm_mul_le _ _
      _ ≤ ‖V‖ * 2 := mul_le_mul_of_nonneg_left hu2 (norm_nonneg _)
      _ = 2 * ‖V‖ := by ring

omit [CompleteSpace X] in
theorem apply_of_mul_eq_one (A B : X →L[ℝ] X) (h : A * B = 1) (z : X) : A (B z) = z := by
  have h1 : (A * B) z = (1 : X →L[ℝ] X) z := by rw [h]
  exact h1

theorem winv_bound (W V V' : X →L[ℝ] X) (F₁ F₂ : X →L[ℝ] X) {ε β v : ℝ} (hε : 0 ≤ ε)
    (hF₁ : ‖F₁‖ ≤ β) (hF₂ : ‖F₂‖ ≤ β) (hεβ : ε * β ≤ 1 / 2) (hR : W * V = 1 + ε • F₁)
    (hL : V' * W = 1 + ε • F₂) (hv0 : 0 ≤ v) (hv : ∀ z, ‖V z‖ ≤ v * ‖z‖) :
    ∃ Winv : X →L[ℝ] X, (∀ z, W (Winv z) = z) ∧ (∀ z, Winv (W z) = z) ∧
      ∀ z, ‖Winv z‖ ≤ 2 * v * ‖z‖ := by
  obtain ⟨Winv, h1, h2, h3⟩ := two_sided W V V' F₁ F₂ hε hF₁ hF₂ hεβ hR hL
  have hV : ‖V‖ ≤ v := ContinuousLinearMap.opNorm_le_bound V hv0 hv
  refine ⟨Winv, apply_of_mul_eq_one W Winv h1, apply_of_mul_eq_one Winv W h2, fun z => ?_⟩
  calc ‖Winv z‖ ≤ ‖Winv‖ * ‖z‖ := Winv.le_opNorm z
    _ ≤ 2 * v * ‖z‖ := mul_le_mul_of_nonneg_right (h3.trans (by linarith)) (norm_nonneg _)

end QBIR76N197cFrozenInverse
#print axioms QBIR76N197cFrozenInverse.small_norm
#print axioms QBIR76N197cFrozenInverse.neumann_unit
#print axioms QBIR76N197cFrozenInverse.two_sided
#print axioms QBIR76N197cFrozenInverse.apply_of_mul_eq_one
#print axioms QBIR76N197cFrozenInverse.winv_bound


/- FHT original lines 121500–121778; namespace and dependency adaptation. -/
namespace QBIR76N199Closure

set_option maxHeartbeats 1000000

theorem norm_sub_smul_le {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {ε : ℝ} (hε : 0 ≤ ε)
    (u v : Y) : ‖u - ε • v‖ ≤ ‖u‖ + ε * ‖v‖ := by
  refine (norm_sub_le _ _).trans (le_of_eq ?_)
  rw [norm_smul, Real.norm_of_nonneg hε]

section Abstract

variable {X Z Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Z]
  [NormedSpace ℝ Z] [CompleteSpace Z] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The fixed-point map in the corrected variable `z = W x`. -/
noncomputable def clMap (Binv : Y →L[ℝ] Z) (Winv : Z →L[ℝ] X) (E : X →L[ℝ] Y) (q : Y) (Nl : X → Y)
    (ε : ℝ) (z : Z) : Z :=
  Binv (ε • q + Nl (Winv z) - ε • E (Winv z))

omit [CompleteSpace Z] in
theorem clMap_diff (Binv : Y →L[ℝ] Z) (Winv : Z →L[ℝ] X) (E : X →L[ℝ] Y) (q : Y) (Nl : X → Y)
    (ε : ℝ) (z z' : Z) :
    clMap Binv Winv E q Nl ε z - clMap Binv Winv E q Nl ε z' =
      Binv ((Nl (Winv z) - Nl (Winv z')) - ε • E (Winv z - Winv z')) := by
  unfold clMap
  rw [← map_sub Binv]
  refine congrArg (fun y : Y => Binv y) ?_
  rw [map_sub E, smul_sub]
  abel

omit [CompleteSpace Z] in
theorem clMap_zero (Binv : Y →L[ℝ] Z) (Winv : Z →L[ℝ] X) (E : X →L[ℝ] Y) (q : Y) (Nl : X → Y)
    (hN0 : Nl 0 = 0) (ε : ℝ) : clMap Binv Winv E q Nl ε 0 = Binv (ε • q) := by
  unfold clMap
  rw [map_zero Winv, hN0, map_zero E, smul_zero, add_zero, sub_zero]

omit [CompleteSpace Z] in
theorem clMap_lip (Binv : Y →L[ℝ] Z) (Winv : Z →L[ℝ] X) (E : X →L[ℝ] Y) (q : Y) (Nl : X → Y)
    {Γ ω CE ε ℓ r : ℝ} (hΓ : ∀ y, ‖Binv y‖ ≤ Γ * ‖y‖) (hω : ∀ z, ‖Winv z‖ ≤ ω * ‖z‖)
    (hE : ∀ x, ‖E x‖ ≤ CE * ‖x‖) (hε : 0 ≤ ε) (hΓ0 : 0 ≤ Γ) (hCE : 0 ≤ CE) (hℓ : 0 ≤ ℓ)
    (hNlip : ∀ x x', ‖x‖ ≤ ω * r → ‖x'‖ ≤ ω * r → ‖Nl x - Nl x'‖ ≤ ℓ * ‖x - x'‖)
    (hsmall : Γ * (ε * CE + ℓ) * ω ≤ 1 / 2) (hω0 : 0 ≤ ω) (z z' : Z) (hz : ‖z‖ ≤ r)
    (hz' : ‖z'‖ ≤ r) :
    ‖clMap Binv Winv E q Nl ε z - clMap Binv Winv E q Nl ε z'‖ ≤ 1 / 2 * ‖z - z'‖ := by
  rw [clMap_diff]
  have ha : ‖Winv z‖ ≤ ω * r :=
    (hω z).trans (mul_le_mul_of_nonneg_left hz hω0)
  have ha' : ‖Winv z'‖ ≤ ω * r :=
    (hω z').trans (mul_le_mul_of_nonneg_left hz' hω0)
  have hd : ‖Winv z - Winv z'‖ ≤ ω * ‖z - z'‖ := by
    rw [← map_sub Winv]
    exact hω (z - z')
  have h1 : ‖Nl (Winv z) - Nl (Winv z')‖ ≤ ℓ * ‖Winv z - Winv z'‖ := hNlip _ _ ha ha'
  have h2 : ‖E (Winv z - Winv z')‖ ≤ CE * ‖Winv z - Winv z'‖ := hE _
  have h3 : ‖(Nl (Winv z) - Nl (Winv z')) - ε • E (Winv z - Winv z')‖ ≤
      (ε * CE + ℓ) * ‖Winv z - Winv z'‖ := by
    have h4 := norm_sub_smul_le hε (Nl (Winv z) - Nl (Winv z')) (E (Winv z - Winv z'))
    have h5 := mul_le_mul_of_nonneg_left h2 hε
    have e : (ε * CE + ℓ) * ‖Winv z - Winv z'‖ =
        ℓ * ‖Winv z - Winv z'‖ + ε * (CE * ‖Winv z - Winv z'‖) := by ring
    rw [e]
    linarith
  have hK : 0 ≤ ε * CE + ℓ := by
    have := mul_nonneg hε hCE
    linarith
  have h6 : (ε * CE + ℓ) * ‖Winv z - Winv z'‖ ≤ (ε * CE + ℓ) * (ω * ‖z - z'‖) :=
    mul_le_mul_of_nonneg_left hd hK
  have h7 := hΓ ((Nl (Winv z) - Nl (Winv z')) - ε • E (Winv z - Winv z'))
  have h8 : Γ * ‖(Nl (Winv z) - Nl (Winv z')) - ε • E (Winv z - Winv z')‖ ≤
      Γ * ((ε * CE + ℓ) * (ω * ‖z - z'‖)) :=
    mul_le_mul_of_nonneg_left (h3.trans h6) hΓ0
  have h9 : Γ * ((ε * CE + ℓ) * (ω * ‖z - z'‖)) ≤ 1 / 2 * ‖z - z'‖ := by
    have e : Γ * ((ε * CE + ℓ) * (ω * ‖z - z'‖)) = (Γ * (ε * CE + ℓ) * ω) * ‖z - z'‖ := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right hsmall (norm_nonneg _)
  linarith

omit [CompleteSpace Z] in
theorem clMap_ball (Binv : Y →L[ℝ] Z) (Winv : Z →L[ℝ] X) (E : X →L[ℝ] Y) (q : Y) (Nl : X → Y)
    (hN0 : Nl 0 = 0) {Γ ω CE ε ℓ r Q : ℝ} (hΓ : ∀ y, ‖Binv y‖ ≤ Γ * ‖y‖)
    (hω : ∀ z, ‖Winv z‖ ≤ ω * ‖z‖) (hE : ∀ x, ‖E x‖ ≤ CE * ‖x‖) (hq : ‖q‖ ≤ Q) (hε : 0 ≤ ε)
    (hΓ0 : 0 ≤ Γ) (hCE : 0 ≤ CE) (hℓ : 0 ≤ ℓ) (hr : 0 ≤ r)
    (hNlip : ∀ x x', ‖x‖ ≤ ω * r → ‖x'‖ ≤ ω * r → ‖Nl x - Nl x'‖ ≤ ℓ * ‖x - x'‖)
    (hsmall : Γ * (ε * CE + ℓ) * ω ≤ 1 / 2) (hω0 : 0 ≤ ω) (z : Z) (hz : ‖z‖ ≤ r) :
    ‖clMap Binv Winv E q Nl ε z‖ ≤ 1 / 2 * ‖z‖ + Γ * (ε * Q) := by
  have h0 : ‖(0 : Z)‖ ≤ r := by
    rw [norm_zero]
    exact hr
  have hl := clMap_lip Binv Winv E q Nl hΓ hω hE hε hΓ0 hCE hℓ hNlip hsmall hω0 z 0 hz h0
  rw [sub_zero] at hl
  have hT0 : ‖clMap Binv Winv E q Nl ε 0‖ ≤ Γ * (ε * Q) := by
    rw [clMap_zero Binv Winv E q Nl hN0]
    refine (hΓ _).trans (mul_le_mul_of_nonneg_left ?_ hΓ0)
    rw [norm_smul, Real.norm_of_nonneg hε]
    exact mul_le_mul_of_nonneg_left hq hε
  have e : clMap Binv Winv E q Nl ε z =
      (clMap Binv Winv E q Nl ε z - clMap Binv Winv E q Nl ε 0) + clMap Binv Winv E q Nl ε 0 := by
    abel
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add hl hT0)

/-- Abstract closure: the corrected bordered equation has exactly one solution in the ball. -/
theorem closure_fixed_point (B : Z →L[ℝ] Y) (Binv : Y →L[ℝ] Z) (hB1 : ∀ y, B (Binv y) = y)
    (hB2 : ∀ z, Binv (B z) = z) (W : X →L[ℝ] Z) (Winv : Z →L[ℝ] X) (hW1 : ∀ z, W (Winv z) = z)
    (hW2 : ∀ x, Winv (W x) = x) (E : X →L[ℝ] Y) (q : Y) (Nl : X → Y) (hN0 : Nl 0 = 0)
    {Γ ω CE ε ℓ r Q : ℝ} (hΓ : ∀ y, ‖Binv y‖ ≤ Γ * ‖y‖) (hω : ∀ z, ‖Winv z‖ ≤ ω * ‖z‖)
    (hE : ∀ x, ‖E x‖ ≤ CE * ‖x‖) (hq : ‖q‖ ≤ Q) (hε : 0 ≤ ε) (hΓ0 : 0 ≤ Γ) (hCE : 0 ≤ CE)
    (hℓ : 0 ≤ ℓ) (hω0 : 0 ≤ ω)
    (hNlip : ∀ x x', ‖x‖ ≤ ω * r → ‖x'‖ ≤ ω * r → ‖Nl x - Nl x'‖ ≤ ℓ * ‖x - x'‖)
    (hsmall : Γ * (ε * CE + ℓ) * ω ≤ 1 / 2) (hrad : 2 * (Γ * (ε * Q)) ≤ r) :
    ∃ x, B (W x) + ε • E x = ε • q + Nl x ∧ ‖W x‖ ≤ 2 * (Γ * (ε * Q)) ∧
      ∀ x', ‖W x'‖ ≤ r → B (W x') + ε • E x' = ε • q + Nl x' → x' = x := by
  have hQ : 0 ≤ Γ * (ε * Q) := by
    have := norm_nonneg q
    exact mul_nonneg hΓ0 (mul_nonneg hε (by linarith))
  have hr : 0 ≤ r := by linarith
  obtain ⟨z, hz, hTz, huniq⟩ := QBIR76N194RestFixedPoint.ball_fixed_point
    (clMap Binv Winv E q Nl ε) hr (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    (fun u hu => by
      have h := clMap_ball Binv Winv E q Nl hN0 hΓ hω hE hq hε hΓ0 hCE hℓ hr hNlip hsmall hω0 u hu
      linarith)
    (fun u v hu hv => clMap_lip Binv Winv E q Nl hΓ hω hE hε hΓ0 hCE hℓ hNlip hsmall hω0 u v hu hv)
  have hsol : ∀ x : X, clMap Binv Winv E q Nl ε (W x) = W x →
      B (W x) + ε • E x = ε • q + Nl x := by
    intro x hx
    have h1 : B (clMap Binv Winv E q Nl ε (W x)) = ε • q + Nl x - ε • E x := by
      unfold clMap
      rw [hB1, hW2]
    rw [hx] at h1
    rw [h1]
    abel
  have hfix : ∀ x : X, B (W x) + ε • E x = ε • q + Nl x →
      clMap Binv Winv E q Nl ε (W x) = W x := by
    intro x hx
    unfold clMap
    rw [hW2]
    have e : ε • q + Nl x - ε • E x = B (W x) := by
      rw [← hx]
      abel
    rw [e, hB2]
  refine ⟨Winv z, ?_, ?_, ?_⟩
  · apply hsol
    rw [hW1]
    exact hTz
  · rw [hW1]
    have h := clMap_ball Binv Winv E q Nl hN0 hΓ hω hE hq hε hΓ0 hCE hℓ hr hNlip hsmall hω0 z hz
    rw [hTz] at h
    linarith
  · intro x' hx' heq
    have h1 : W x' = z := huniq (W x') hx' (hfix x' heq)
    rw [← h1, hW2]

end Abstract

section SmallMass

variable {X Z Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Z]
  [NormedSpace ℝ Z] [CompleteSpace Z] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The combined smallness constant. -/
noncomputable def Kone (κ CE KG KM Γ Q ω : ℝ) : ℝ := κ * CE + 2 * KG * ω * Γ * κ * Q + KM

/-- Explicit admissible mass bound. -/
noncomputable def mzero (κ CE KG KM Γ Q ω ρ₀ mW : ℝ) : ℝ :=
  min (min 1 mW) (1 / (1 + 2 * Γ * ω * Kone κ CE KG KM Γ Q ω + 2 * ω * Γ * κ * Q / ρ₀))

theorem kone_nonneg {κ CE KG KM Γ Q ω : ℝ} (hκ : 0 ≤ κ) (hCE : 0 ≤ CE) (hKG : 0 ≤ KG)
    (hKM : 0 ≤ KM) (hΓ : 0 ≤ Γ) (hQ : 0 ≤ Q) (hω : 0 ≤ ω) :
    0 ≤ 2 * Γ * ω * Kone κ CE KG KM Γ Q ω := by
  unfold Kone
  have h2 : (0 : ℝ) ≤ 2 := by norm_num
  exact mul_nonneg (mul_nonneg (mul_nonneg h2 hΓ) hω) (add_nonneg (add_nonneg (mul_nonneg hκ hCE)
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h2 hKG) hω) hΓ) hκ) hQ)) hKM)

theorem rate_nonneg {κ Γ Q ω ρ₀ : ℝ} (hκ : 0 ≤ κ) (hΓ : 0 ≤ Γ) (hQ : 0 ≤ Q) (hω : 0 ≤ ω)
    (hρ : 0 < ρ₀) : 0 ≤ 2 * ω * Γ * κ * Q / ρ₀ := by
  have h2 : (0 : ℝ) ≤ 2 := by norm_num
  exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h2 hω) hΓ) hκ) hQ) hρ.le

theorem mzero_pos {κ CE KG KM Γ Q ω ρ₀ mW : ℝ} (hκ : 0 ≤ κ) (hCE : 0 ≤ CE) (hKG : 0 ≤ KG)
    (hKM : 0 ≤ KM) (hΓ : 0 ≤ Γ) (hQ : 0 ≤ Q) (hω : 0 ≤ ω) (hρ : 0 < ρ₀) (hmW : 0 < mW) :
    0 < mzero κ CE KG KM Γ Q ω ρ₀ mW := by
  have h1 := kone_nonneg (KG := KG) hκ hCE hKG hKM hΓ hQ hω
  have h2 := rate_nonneg hκ hΓ hQ hω hρ
  unfold mzero
  apply lt_min (lt_min one_pos hmW)
  apply div_pos one_pos
  linarith

theorem rate_le {a b m : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hm0 : 0 ≤ m)
    (hm : m ≤ 1 / (1 + a + b)) : a * m ≤ 1 ∧ b * m ≤ 1 := by
  have hpos : 0 < 1 + a + b := by linarith
  rw [le_div_iff₀ hpos] at hm
  constructor
  · have := mul_nonneg hb hm0
    nlinarith
  · have := mul_nonneg ha hm0
    nlinarith

theorem small_conditions {κ CE KG KM Γ Q ω ρ₀ mW m : ℝ} (hκ : 0 ≤ κ) (hCE : 0 ≤ CE)
    (hKG : 0 ≤ KG) (hKM : 0 ≤ KM) (hΓ : 0 ≤ Γ) (hQ : 0 ≤ Q) (hω : 0 ≤ ω) (hρ : 0 < ρ₀)
    (hm0 : 0 < m) (hm : m ≤ mzero κ CE KG KM Γ Q ω ρ₀ mW) :
    m ≤ 1 ∧ m ≤ mW ∧
      Γ * (κ * m ^ 2 * CE + (KG * (ω * (2 * (Γ * (κ * m ^ 2 * Q)))) + KM * m ^ 2)) * ω ≤ 1 / 2 ∧
      ω * (2 * (Γ * (κ * m ^ 2 * Q))) ≤ ρ₀ := by
  unfold mzero at hm
  have hm1 : m ≤ 1 := (hm.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hmW : m ≤ mW := (hm.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hm3 := hm.trans (min_le_right _ _)
  have ha := kone_nonneg (KG := KG) hκ hCE hKG hKM hΓ hQ hω
  have hb := rate_nonneg hκ hΓ hQ hω hρ
  obtain ⟨h1, h2⟩ := rate_le ha hb hm0.le hm3
  have hsq : m ^ 2 ≤ m := by nlinarith
  refine ⟨hm1, hmW, ?_, ?_⟩
  · have e : Γ * (κ * m ^ 2 * CE + (KG * (ω * (2 * (Γ * (κ * m ^ 2 * Q)))) + KM * m ^ 2)) * ω =
        (2 * Γ * ω * Kone κ CE KG KM Γ Q ω) * m ^ 2 / 2 := by
      unfold Kone
      ring
    rw [e]
    have h3 : (2 * Γ * ω * Kone κ CE KG KM Γ Q ω) * m ^ 2 ≤
        (2 * Γ * ω * Kone κ CE KG KM Γ Q ω) * m :=
      mul_le_mul_of_nonneg_left hsq ha
    linarith
  · have h3 : (2 * ω * Γ * κ * Q / ρ₀) * m ^ 2 ≤ (2 * ω * Γ * κ * Q / ρ₀) * m :=
      mul_le_mul_of_nonneg_left hsq hb
    have h4 : (2 * ω * Γ * κ * Q / ρ₀) * m ^ 2 ≤ 1 := h3.trans h2
    have e : (2 * ω * Γ * κ * Q / ρ₀) * m ^ 2 = (ω * (2 * (Γ * (κ * m ^ 2 * Q)))) / ρ₀ := by ring
    rw [e, div_le_iff₀ hρ, one_mul] at h4
    exact h4

/-- MAIN THEOREM (abstract form of §12.3). For every small mass the self-consistent equation has
    exactly one solution near the massless anomaly cycle, and the correction is `O(κ m²)`. -/
theorem small_mass_closure (B : Z →L[ℝ] Y) (Binv : Y →L[ℝ] Z) (hB1 : ∀ y, B (Binv y) = y)
    (hB2 : ∀ z, Binv (B z) = z) {Γ : ℝ} (hΓ0 : 0 ≤ Γ) (hΓ : ∀ y, ‖Binv y‖ ≤ Γ * ‖y‖)
    (W : ℝ → X →L[ℝ] Z) (Winv : ℝ → Z →L[ℝ] X) (hW1 : ∀ m z, W m (Winv m z) = z)
    (hW2 : ∀ m x, Winv m (W m x) = x) {ω mW : ℝ} (hω0 : 0 ≤ ω) (hmW : 0 < mW)
    (hω : ∀ m, 0 < m → m ≤ mW → ∀ z, ‖Winv m z‖ ≤ ω * ‖z‖)
    (E : ℝ → X →L[ℝ] Y) {CE : ℝ} (hCE : 0 ≤ CE) (hE : ∀ m x, ‖E m x‖ ≤ CE * ‖x‖)
    (q : ℝ → Y) {Q : ℝ} (hq : ∀ m, ‖q m‖ ≤ Q)
    (Nl : ℝ → X → Y) (hN0 : ∀ m, Nl m 0 = 0) {KG KM ρ₀ : ℝ} (hKG : 0 ≤ KG) (hKM : 0 ≤ KM)
    (hρ₀ : 0 < ρ₀)
    (hNlip : ∀ m, 0 < m → m ≤ 1 → ∀ ρ, 0 ≤ ρ → ρ ≤ ρ₀ → ∀ x x', ‖x‖ ≤ ρ → ‖x'‖ ≤ ρ →
      ‖Nl m x - Nl m x'‖ ≤ (KG * ρ + KM * m ^ 2) * ‖x - x'‖)
    {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ m₀ : ℝ, m₀ > 0 ∧ ∀ m : ℝ, 0 < m → m ≤ m₀ → ∃ x,
      B (W m x) + (κ * m ^ 2) • E m x = (κ * m ^ 2) • q m + Nl m x ∧
      ‖W m x‖ ≤ 2 * (Γ * (κ * m ^ 2 * Q)) ∧ ‖x‖ ≤ 2 * ω * Γ * κ * Q * m ^ 2 ∧
      ∀ x', ‖W m x'‖ ≤ 2 * (Γ * (κ * m ^ 2 * Q)) →
        B (W m x') + (κ * m ^ 2) • E m x' = (κ * m ^ 2) • q m + Nl m x' → x' = x := by
  have hQ : 0 ≤ Q := le_trans (norm_nonneg _) (hq 0)
  refine ⟨mzero κ CE KG KM Γ Q ω ρ₀ mW, mzero_pos hκ hCE hKG hKM hΓ0 hQ hω0 hρ₀ hmW, ?_⟩
  intro m hm0 hm
  obtain ⟨hm1, hmW', hsmall, hrad⟩ := small_conditions hκ hCE hKG hKM hΓ0 hQ hω0 hρ₀ hm0 hm
  have hε : 0 ≤ κ * m ^ 2 := mul_nonneg hκ (sq_nonneg m)
  have hr0 : 0 ≤ 2 * (Γ * (κ * m ^ 2 * Q)) :=
    mul_nonneg (by norm_num) (mul_nonneg hΓ0 (mul_nonneg hε hQ))
  have hr1 : 0 ≤ ω * (2 * (Γ * (κ * m ^ 2 * Q))) := mul_nonneg hω0 hr0
  have hlip : ∀ x x', ‖x‖ ≤ ω * (2 * (Γ * (κ * m ^ 2 * Q))) →
      ‖x'‖ ≤ ω * (2 * (Γ * (κ * m ^ 2 * Q))) →
      ‖Nl m x - Nl m x'‖ ≤ (KG * (ω * (2 * (Γ * (κ * m ^ 2 * Q)))) + KM * m ^ 2) * ‖x - x'‖ :=
    fun x x' hx hx' => hNlip m hm0 hm1 _ hr1 hrad x x' hx hx'
  have hℓ : 0 ≤ KG * (ω * (2 * (Γ * (κ * m ^ 2 * Q)))) + KM * m ^ 2 :=
    add_nonneg (mul_nonneg hKG hr1) (mul_nonneg hKM (sq_nonneg m))
  obtain ⟨x, hx, hWx, huniq⟩ := closure_fixed_point B Binv hB1 hB2 (W m) (Winv m) (hW1 m) (hW2 m)
    (E m) (q m) (Nl m) (hN0 m) hΓ (hω m hm0 hmW') (hE m) (hq m) hε hΓ0 hCE hℓ hω0 hlip hsmall
    (le_refl _)
  refine ⟨x, hx, hWx, ?_, huniq⟩
  have h1 : ‖x‖ ≤ ω * ‖W m x‖ := by
    have h := hω m hm0 hmW' (W m x)
    rwa [hW2] at h
  have h2 : ω * ‖W m x‖ ≤ ω * (2 * (Γ * (κ * m ^ 2 * Q))) := mul_le_mul_of_nonneg_left hWx hω0
  have e : 2 * ω * Γ * κ * Q * m ^ 2 = ω * (2 * (Γ * (κ * m ^ 2 * Q))) := by ring
  rw [e]
  linarith

end SmallMass

end QBIR76N199Closure
#print axioms QBIR76N199Closure.norm_sub_smul_le
#print axioms QBIR76N199Closure.clMap_diff
#print axioms QBIR76N199Closure.clMap_zero
#print axioms QBIR76N199Closure.clMap_lip
#print axioms QBIR76N199Closure.clMap_ball
#print axioms QBIR76N199Closure.closure_fixed_point
#print axioms QBIR76N199Closure.kone_nonneg
#print axioms QBIR76N199Closure.rate_nonneg
#print axioms QBIR76N199Closure.mzero_pos
#print axioms QBIR76N199Closure.rate_le
#print axioms QBIR76N199Closure.small_conditions
#print axioms QBIR76N199Closure.small_mass_closure


/- FHT original lines 121801–121900; namespace and dependency adaptation. -/
namespace QBIR76N199bClosureZ

set_option maxHeartbeats 1000000


open QBIR76N199Closure

variable {X Z Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Z]
  [NormedSpace ℝ Z] [CompleteSpace Z] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

omit [CompleteSpace Z] in
theorem fixed_iff (B : Z →L[ℝ] Y) (Binv : Y →L[ℝ] Z) (hB1 : ∀ y, B (Binv y) = y)
    (hB2 : ∀ z, Binv (B z) = z) (Winv : Z →L[ℝ] X) (E : X →L[ℝ] Y) (q : Y) (Nl : X → Y) (ε : ℝ)
    (z : Z) :
    clMap Binv Winv E q Nl ε z = z ↔ B z + ε • E (Winv z) = ε • q + Nl (Winv z) := by
  constructor
  · intro h
    have h1 : B (clMap Binv Winv E q Nl ε z) = ε • q + Nl (Winv z) - ε • E (Winv z) := by
      unfold clMap
      rw [hB1]
    rw [h] at h1
    rw [h1]
    abel
  · intro h
    unfold clMap
    have e : ε • q + Nl (Winv z) - ε • E (Winv z) = B z := by
      rw [← h]
      abel
    rw [e, hB2]

theorem closure_z (B : Z →L[ℝ] Y) (Binv : Y →L[ℝ] Z) (hB1 : ∀ y, B (Binv y) = y)
    (hB2 : ∀ z, Binv (B z) = z) (Winv : Z →L[ℝ] X) (E : X →L[ℝ] Y) (q : Y) (Nl : X → Y)
    (hN0 : Nl 0 = 0) {Γ ω CE ε ℓ r Q : ℝ} (hΓ : ∀ y, ‖Binv y‖ ≤ Γ * ‖y‖)
    (hω : ∀ z, ‖Winv z‖ ≤ ω * ‖z‖) (hE : ∀ x, ‖E x‖ ≤ CE * ‖x‖) (hq : ‖q‖ ≤ Q) (hε : 0 ≤ ε)
    (hΓ0 : 0 ≤ Γ) (hCE : 0 ≤ CE) (hℓ : 0 ≤ ℓ) (hω0 : 0 ≤ ω)
    (hNlip : ∀ x x', ‖x‖ ≤ ω * r → ‖x'‖ ≤ ω * r → ‖Nl x - Nl x'‖ ≤ ℓ * ‖x - x'‖)
    (hsmall : Γ * (ε * CE + ℓ) * ω ≤ 1 / 2) (hrad : 2 * (Γ * (ε * Q)) ≤ r) :
    ∃ z : Z, ‖z‖ ≤ 2 * (Γ * (ε * Q)) ∧ B z + ε • E (Winv z) = ε • q + Nl (Winv z) ∧
      ∀ z', ‖z'‖ ≤ r → B z' + ε • E (Winv z') = ε • q + Nl (Winv z') → z' = z := by
  have hQ : 0 ≤ Γ * (ε * Q) := by
    have := norm_nonneg q
    exact mul_nonneg hΓ0 (mul_nonneg hε (by linarith))
  have hr : 0 ≤ r := by linarith
  obtain ⟨z, hz, hTz, huniq⟩ := QBIR76N194RestFixedPoint.ball_fixed_point
    (clMap Binv Winv E q Nl ε) hr (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    (fun u hu => by
      have h := clMap_ball Binv Winv E q Nl hN0 hΓ hω hE hq hε hΓ0 hCE hℓ hr hNlip hsmall hω0 u hu
      linarith)
    (fun u v hu hv => clMap_lip Binv Winv E q Nl hΓ hω hE hε hΓ0 hCE hℓ hNlip hsmall hω0 u v hu hv)
  refine ⟨z, ?_, (fixed_iff B Binv hB1 hB2 Winv E q Nl ε z).1 hTz, ?_⟩
  · have h := clMap_ball Binv Winv E q Nl hN0 hΓ hω hE hq hε hΓ0 hCE hℓ hr hNlip hsmall hω0 z hz
    rw [hTz] at h
    linarith
  · intro z' hz' heq
    exact huniq z' hz' ((fixed_iff B Binv hB1 hB2 Winv E q Nl ε z').2 heq)

theorem small_mass_closure_z (B : Z →L[ℝ] Y) (Binv : Y →L[ℝ] Z) (hB1 : ∀ y, B (Binv y) = y)
    (hB2 : ∀ z, Binv (B z) = z) {Γ : ℝ} (hΓ0 : 0 ≤ Γ) (hΓ : ∀ y, ‖Binv y‖ ≤ Γ * ‖y‖)
    (Winv : ℝ → Z →L[ℝ] X) {ω mW : ℝ} (hω0 : 0 ≤ ω) (hmW : 0 < mW)
    (hω : ∀ m, 0 < m → m ≤ mW → ∀ z, ‖Winv m z‖ ≤ ω * ‖z‖)
    (E : ℝ → X →L[ℝ] Y) {CE : ℝ} (hCE : 0 ≤ CE) (hE : ∀ m x, ‖E m x‖ ≤ CE * ‖x‖)
    (q : ℝ → Y) {Q : ℝ} (hq : ∀ m, ‖q m‖ ≤ Q)
    (Nl : ℝ → X → Y) (hN0 : ∀ m, Nl m 0 = 0) {KG KM ρ₀ : ℝ} (hKG : 0 ≤ KG) (hKM : 0 ≤ KM)
    (hρ₀ : 0 < ρ₀)
    (hNlip : ∀ m, 0 < m → m ≤ 1 → ∀ ρ, 0 ≤ ρ → ρ ≤ ρ₀ → ∀ x x', ‖x‖ ≤ ρ → ‖x'‖ ≤ ρ →
      ‖Nl m x - Nl m x'‖ ≤ (KG * ρ + KM * m ^ 2) * ‖x - x'‖)
    {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ m₀ : ℝ, m₀ > 0 ∧ ∀ m : ℝ, 0 < m → m ≤ m₀ → ∃ z : Z,
      B z + (κ * m ^ 2) • E m (Winv m z) = (κ * m ^ 2) • q m + Nl m (Winv m z) ∧
      ‖z‖ ≤ 2 * (Γ * (κ * m ^ 2 * Q)) ∧ ‖Winv m z‖ ≤ 2 * ω * Γ * κ * Q * m ^ 2 ∧
      ∀ z', ‖z'‖ ≤ 2 * (Γ * (κ * m ^ 2 * Q)) →
        B z' + (κ * m ^ 2) • E m (Winv m z') = (κ * m ^ 2) • q m + Nl m (Winv m z') → z' = z := by
  have hQ : 0 ≤ Q := le_trans (norm_nonneg _) (hq 0)
  refine ⟨mzero κ CE KG KM Γ Q ω ρ₀ mW, mzero_pos hκ hCE hKG hKM hΓ0 hQ hω0 hρ₀ hmW, ?_⟩
  intro m hm0 hm
  obtain ⟨hm1, hmW', hsmall, hrad⟩ := small_conditions hκ hCE hKG hKM hΓ0 hQ hω0 hρ₀ hm0 hm
  have hε : 0 ≤ κ * m ^ 2 := mul_nonneg hκ (sq_nonneg m)
  have hr0 : 0 ≤ 2 * (Γ * (κ * m ^ 2 * Q)) :=
    mul_nonneg (by norm_num) (mul_nonneg hΓ0 (mul_nonneg hε hQ))
  have hr1 : 0 ≤ ω * (2 * (Γ * (κ * m ^ 2 * Q))) := mul_nonneg hω0 hr0
  have hlip : ∀ x x', ‖x‖ ≤ ω * (2 * (Γ * (κ * m ^ 2 * Q))) →
      ‖x'‖ ≤ ω * (2 * (Γ * (κ * m ^ 2 * Q))) →
      ‖Nl m x - Nl m x'‖ ≤ (KG * (ω * (2 * (Γ * (κ * m ^ 2 * Q)))) + KM * m ^ 2) * ‖x - x'‖ :=
    fun x x' hx hx' => hNlip m hm0 hm1 _ hr1 hrad x x' hx hx'
  have hℓ : 0 ≤ KG * (ω * (2 * (Γ * (κ * m ^ 2 * Q)))) + KM * m ^ 2 :=
    add_nonneg (mul_nonneg hKG hr1) (mul_nonneg hKM (sq_nonneg m))
  obtain ⟨z, hz, hx, huniq⟩ := closure_z B Binv hB1 hB2 (Winv m) (E m) (q m) (Nl m) (hN0 m) hΓ
    (hω m hm0 hmW') (hE m) (hq m) hε hΓ0 hCE hℓ hω0 hlip hsmall (le_refl _)
  refine ⟨z, hx, hz, ?_, huniq⟩
  have h1 := hω m hm0 hmW' z
  have h2 : ω * ‖z‖ ≤ ω * (2 * (Γ * (κ * m ^ 2 * Q))) := mul_le_mul_of_nonneg_left hz hω0
  have e : 2 * ω * Γ * κ * Q * m ^ 2 = ω * (2 * (Γ * (κ * m ^ 2 * Q))) := by ring
  rw [e]
  linarith

end QBIR76N199bClosureZ
#print axioms QBIR76N199bClosureZ.fixed_iff
#print axioms QBIR76N199bClosureZ.closure_z
#print axioms QBIR76N199bClosureZ.small_mass_closure_z

namespace QBIR77Growth
open Set Filter
open scoped Topology
set_option maxHeartbeats 1000000

/-! ### A growth estimate without a Gronwall constant -/

theorem sqrt_shift {a ε : ℝ} (ha : 0 ≤ a) (hε : 0 ≤ ε) :
    Real.sqrt (a + ε ^ 2) ≤ Real.sqrt a + ε := by
  have h1 := Real.sq_sqrt ha
  have h2 := mul_nonneg hε (Real.sqrt_nonneg a)
  refine Real.sqrt_le_iff.2 ⟨add_nonneg (Real.sqrt_nonneg a) hε, ?_⟩
  have e : (Real.sqrt a + ε) ^ 2 = Real.sqrt a ^ 2 + 2 * (ε * Real.sqrt a) + ε ^ 2 := by ring
  rw [e, h1]
  linarith

/-- If N ≥ 0 and N' ≤ 2 P √N, then √N grows at most with speed P. -/
theorem growth {N N' : ℝ → ℝ} {e P : ℝ} (hP : 0 ≤ P) (hc : ContinuousOn N (Icc 0 e))
    (hd : ∀ t ∈ Ioo 0 e, HasDerivAt N (N' t) t) (h0 : ∀ t ∈ Icc 0 e, 0 ≤ N t)
    (hb : ∀ t ∈ Ioo 0 e, N' t ≤ 2 * P * Real.sqrt (N t)) {t : ℝ} (ht : t ∈ Icc 0 e) :
    Real.sqrt (N t) ≤ Real.sqrt (N 0) + P * t := by
  have z0 : (0 : ℝ) ∈ Icc 0 e := ⟨le_refl _, ht.1.trans ht.2⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hp : ∀ s ∈ Icc 0 e, 0 < N s + ε ^ 2 := fun s hs =>
    add_pos_of_nonneg_of_pos (h0 s hs) (pow_pos hε 2)
  have hcf : ContinuousOn (fun s : ℝ => Real.sqrt (N s + ε ^ 2) - P * s) (Icc 0 e) :=
    ((hc.add continuousOn_const).sqrt).sub (continuousOn_const.mul continuousOn_id)
  have hdf : ∀ s ∈ Ioo 0 e, HasDerivAt (fun r : ℝ => Real.sqrt (N r + ε ^ 2) - P * r)
      (N' s / (2 * Real.sqrt (N s + ε ^ 2)) - P) s := by
    intro s hs
    have h1 : HasDerivAt (fun r : ℝ => N r + ε ^ 2) (N' s) s := (hd s hs).add_const (ε ^ 2)
    have h2 := h1.sqrt (hp s ⟨hs.1.le, hs.2.le⟩).ne'
    have h3 : HasDerivAt (fun r : ℝ => P * r) P s := by
      have h := (hasDerivAt_id' s).const_mul P
      rw [mul_one] at h
      exact h
    exact h2.sub h3
  have hdiff : DifferentiableOn ℝ (fun s : ℝ => Real.sqrt (N s + ε ^ 2) - P * s)
      (interior (Icc 0 e)) := by
    rw [interior_Icc]
    exact fun s hs => (hdf s hs).differentiableAt.differentiableWithinAt
  have hneg : ∀ s ∈ interior (Icc 0 e),
      deriv (fun s : ℝ => Real.sqrt (N s + ε ^ 2) - P * s) s ≤ 0 := by
    rw [interior_Icc]
    intro s hs
    rw [(hdf s hs).deriv]
    have hs2 : s ∈ Icc 0 e := ⟨hs.1.le, hs.2.le⟩
    have a1 := hb s hs
    have a2 : Real.sqrt (N s) ≤ Real.sqrt (N s + ε ^ 2) :=
      Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
    have a3 := Real.sqrt_pos.2 (hp s hs2)
    have a4 := mul_le_mul_of_nonneg_left a2 hP
    have a5 : N' s / (2 * Real.sqrt (N s + ε ^ 2)) ≤ P := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    linarith
  have h5 := antitoneOn_of_deriv_nonpos (convex_Icc 0 e) hcf hdiff hneg z0 ht ht.1
  have h6 : Real.sqrt (N t + ε ^ 2) - P * t ≤ Real.sqrt (N 0 + ε ^ 2) - P * 0 := h5
  have h7 : Real.sqrt (N t) ≤ Real.sqrt (N t + ε ^ 2) :=
    Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
  have h8 := sqrt_shift (h0 0 z0) hε.le
  rw [mul_zero, sub_zero] at h6
  linarith


end QBIR77Growth

namespace QBIR77ModeFixedPoint

set_option maxHeartbeats 1000000

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

/-- The fixed-point map of one mode on pairs `(u, w)`. -/
def tmap (G cj : R →L[ℝ] R) (M : R) (x : R × R) : R × R :=
  ((2 : ℝ) • G (M * (1 + x.2)), -((1 / 2 : ℝ) • (x.1 * cj x.1 + x.2 * x.2)))

section Bounds

variable {G cj : R →L[ℝ] R} {γ : ℝ} (hγ : 0 ≤ γ) (hG : ∀ v, ‖G v‖ ≤ γ * ‖v‖)
  (hcj : ∀ v, ‖cj v‖ ≤ ‖v‖) (h1 : ‖(1 : R)‖ ≤ 1)

include hG in
omit [CompleteSpace R] in
theorem two_G (v : R) : ‖(2 : ℝ) • G v‖ ≤ 2 * γ * ‖v‖ := by
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_assoc]
  exact mul_le_mul_of_nonneg_left (hG v) (by norm_num)

include h1 in
omit [NormedAlgebra ℝ R] [CompleteSpace R] in
theorem one_add_le (w : R) : ‖(1 : R) + w‖ ≤ 1 + ‖w‖ :=
  (norm_add_le _ _).trans (by linarith)

include hγ hG h1 in
omit [CompleteSpace R] in
theorem first_norm (M w : R) :
    ‖(2 : ℝ) • G (M * (1 + w))‖ ≤ 2 * γ * (‖M‖ * (1 + ‖w‖)) := by
  refine (two_G hG _).trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by norm_num) hγ))
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (one_add_le h1 w) (norm_nonneg _))

include hcj in
omit [CompleteSpace R] in
theorem quad_norm (u w : R) :
    ‖-((1 / 2 : ℝ) • (u * cj u + w * w))‖ ≤ (‖u‖ ^ 2 + ‖w‖ ^ 2) / 2 := by
  rw [norm_neg, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have h2 : ‖u * cj u‖ ≤ ‖u‖ ^ 2 := by
    rw [sq]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hcj u) (norm_nonneg _))
  have h3 : ‖w * w‖ ≤ ‖w‖ ^ 2 := by
    rw [sq]
    exact norm_mul_le _ _
  have h4 := norm_add_le (u * cj u) (w * w)
  linarith

include hγ hG in
omit [CompleteSpace R] in
theorem first_diff (M w w' : R) :
    ‖(2 : ℝ) • G (M * (1 + w)) - (2 : ℝ) • G (M * (1 + w'))‖ ≤ 2 * γ * (‖M‖ * ‖w - w'‖) := by
  have e : (2 : ℝ) • G (M * (1 + w)) - (2 : ℝ) • G (M * (1 + w')) = (2 : ℝ) • G (M * (w - w')) := by
    rw [← smul_sub, ← map_sub, ← mul_sub, add_sub_add_left_eq_sub]
  rw [e]
  exact (two_G hG _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (mul_nonneg (by norm_num) hγ))

include hcj in
omit [CompleteSpace R] in
theorem quad_diff (u w u' w' : R) :
    ‖-((1 / 2 : ℝ) • (u * cj u + w * w)) - -((1 / 2 : ℝ) • (u' * cj u' + w' * w'))‖ ≤
      ((‖u‖ + ‖u'‖) * ‖u - u'‖ + (‖w‖ + ‖w'‖) * ‖w - w'‖) / 2 := by
  have e1 : u * cj u - u' * cj u' = (u - u') * cj u + u' * cj (u - u') := by
    rw [map_sub, sub_mul, mul_sub]
    abel
  have e2 : w * w - w' * w' = (w - w') * w + w' * (w - w') := by
    rw [sub_mul, mul_sub]
    abel
  have e : -((1 / 2 : ℝ) • (u * cj u + w * w)) - -((1 / 2 : ℝ) • (u' * cj u' + w' * w')) =
      -((1 / 2 : ℝ) • (((u - u') * cj u + u' * cj (u - u')) + ((w - w') * w + w' * (w - w')))) := by
    rw [← e1, ← e2]
    simp only [smul_add, smul_sub]
    abel
  rw [e, norm_neg, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have a1 : ‖(u - u') * cj u‖ ≤ ‖u - u'‖ * ‖u‖ :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hcj u) (norm_nonneg _))
  have a2 : ‖u' * cj (u - u')‖ ≤ ‖u'‖ * ‖u - u'‖ :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hcj _) (norm_nonneg _))
  have a3 : ‖(w - w') * w‖ ≤ ‖w - w'‖ * ‖w‖ := norm_mul_le _ _
  have a4 : ‖w' * (w - w')‖ ≤ ‖w'‖ * ‖w - w'‖ := norm_mul_le _ _
  have b1 := norm_add_le ((u - u') * cj u) (u' * cj (u - u'))
  have b2 := norm_add_le ((w - w') * w) (w' * (w - w'))
  have b3 := norm_add_le ((u - u') * cj u + u' * cj (u - u')) ((w - w') * w + w' * (w - w'))
  linarith

end Bounds

section Ball

variable {G cj : R →L[ℝ] R} {γ μ : ℝ} (hγ : 0 ≤ γ) (hG : ∀ v, ‖G v‖ ≤ γ * ‖v‖)
  (hcj : ∀ v, ‖cj v‖ ≤ ‖v‖) (h1 : ‖(1 : R)‖ ≤ 1) (hμ : 0 ≤ μ) (hs : γ * μ ≤ 1 / 16)

include hγ hμ in
theorem gm_nonneg : 0 ≤ γ * μ := mul_nonneg hγ hμ

include hγ hμ hs in
theorem gm_sq : γ * μ * (γ * μ) ≤ 1 / 16 * (γ * μ) :=
  mul_le_mul_of_nonneg_right hs (gm_nonneg hγ hμ)

include hγ hG hcj h1 hμ hs in
omit [CompleteSpace R] in
theorem tmap_maps {M : R} (hM : ‖M‖ ≤ μ) {x : R × R} (hx : ‖x‖ ≤ 4 * γ * μ) :
    ‖tmap G cj M x‖ ≤ 4 * γ * μ := by
  have hx1 : ‖x.1‖ ≤ 4 * γ * μ := (norm_fst_le x).trans hx
  have hx2 : ‖x.2‖ ≤ 4 * γ * μ := (norm_snd_le x).trans hx
  have ht := gm_nonneg hγ hμ
  have hf := first_norm hγ hG h1 M x.2
  have hm : ‖M‖ * (1 + ‖x.2‖) ≤ μ * (1 + 4 * γ * μ) :=
    mul_le_mul hM (by linarith) (add_nonneg zero_le_one (norm_nonneg _)) hμ
  have ht2 := gm_sq hγ hμ hs
  have hf2 : 2 * γ * (‖M‖ * (1 + ‖x.2‖)) ≤ 2 * γ * (μ * (1 + 4 * γ * μ)) :=
    mul_le_mul_of_nonneg_left hm (mul_nonneg (by norm_num) hγ)
  have hq := quad_norm hcj x.1 x.2
  have s1 : ‖x.1‖ ^ 2 ≤ (4 * γ * μ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx1 2
  have s2 : ‖x.2‖ ^ 2 ≤ (4 * γ * μ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx2 2
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · show ‖(2 : ℝ) • G (M * (1 + x.2))‖ ≤ 4 * γ * μ
    linarith
  · show ‖-((1 / 2 : ℝ) • (x.1 * cj x.1 + x.2 * x.2))‖ ≤ 4 * γ * μ
    linarith

include hγ hG hcj hμ in
omit [CompleteSpace R] in
theorem tmap_lip {M : R} (hM : ‖M‖ ≤ μ) {x y : R × R} (hx : ‖x‖ ≤ 4 * γ * μ)
    (hy : ‖y‖ ≤ 4 * γ * μ) : ‖tmap G cj M x - tmap G cj M y‖ ≤ 8 * γ * μ * ‖x - y‖ := by
  have hx1 : ‖x.1‖ ≤ 4 * γ * μ := (norm_fst_le x).trans hx
  have hx2 : ‖x.2‖ ≤ 4 * γ * μ := (norm_snd_le x).trans hx
  have hy1 : ‖y.1‖ ≤ 4 * γ * μ := (norm_fst_le y).trans hy
  have hy2 : ‖y.2‖ ≤ 4 * γ * μ := (norm_snd_le y).trans hy
  have hd1 : ‖x.1 - y.1‖ ≤ ‖x - y‖ := norm_fst_le (x - y)
  have hd2 : ‖x.2 - y.2‖ ≤ ‖x - y‖ := norm_snd_le (x - y)
  have ht := gm_nonneg hγ hμ
  have hn := norm_nonneg (x - y)
  have hf := first_diff hγ hG M x.2 y.2
  have hq := quad_diff hcj x.1 x.2 y.1 y.2
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · show ‖(2 : ℝ) • G (M * (1 + x.2)) - (2 : ℝ) • G (M * (1 + y.2))‖ ≤ 8 * γ * μ * ‖x - y‖
    have h3 : ‖M‖ * ‖x.2 - y.2‖ ≤ μ * ‖x - y‖ := mul_le_mul hM hd2 (norm_nonneg _) hμ
    have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hγ)
    linarith [mul_nonneg ht hn]
  · show ‖-((1 / 2 : ℝ) • (x.1 * cj x.1 + x.2 * x.2)) -
        -((1 / 2 : ℝ) • (y.1 * cj y.1 + y.2 * y.2))‖ ≤ 8 * γ * μ * ‖x - y‖
    have h4 : (‖x.1‖ + ‖y.1‖) * ‖x.1 - y.1‖ ≤ (8 * γ * μ) * ‖x - y‖ :=
      mul_le_mul (by linarith) hd1 (norm_nonneg _) (by linarith)
    have h5 : (‖x.2‖ + ‖y.2‖) * ‖x.2 - y.2‖ ≤ (8 * γ * μ) * ‖x - y‖ :=
      mul_le_mul (by linarith) hd2 (norm_nonneg _) (by linarith)
    linarith

include hγ hG hcj h1 hμ hs in
theorem mode_fixed {M : R} (hM : ‖M‖ ≤ μ) :
    ∃ x : R × R, ‖x‖ ≤ 4 * γ * μ ∧ tmap G cj M x = x ∧
      ∀ y : R × R, ‖y‖ ≤ 4 * γ * μ → tmap G cj M y = y → y = x := by
  have ht := gm_nonneg hγ hμ
  exact QBIR76N194RestFixedPoint.ball_fixed_point (tmap G cj M) (by linarith) (by linarith)
    (by linarith) (fun u hu => tmap_maps hγ hG hcj h1 hμ hs hM hu)
    (fun u v hu hv => tmap_lip hγ hG hcj hμ hM hu hv)

include hγ hcj hμ hs in
omit [CompleteSpace R] in
theorem w_small {M : R} {x : R × R} (hx : ‖x‖ ≤ 4 * γ * μ) (hfix : tmap G cj M x = x) :
    ‖x.2‖ ≤ (4 * γ * μ) ^ 2 := by
  have hx1 : ‖x.1‖ ≤ 4 * γ * μ := (norm_fst_le x).trans hx
  have hx2 : ‖x.2‖ ≤ 4 * γ * μ := (norm_snd_le x).trans hx
  have ht := gm_nonneg hγ hμ
  have e : x.2 = -((1 / 2 : ℝ) • (x.1 * cj x.1 + x.2 * x.2)) := (congrArg Prod.snd hfix).symm
  have hq := quad_norm hcj x.1 x.2
  rw [← e] at hq
  have s1 : ‖x.1‖ ^ 2 ≤ (4 * γ * μ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx1 2
  have s2 : ‖x.2‖ ^ 2 ≤ 4 * γ * μ * ‖x.2‖ := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right hx2 (norm_nonneg _)
  linarith [mul_le_mul_of_nonneg_right hs (norm_nonneg x.2), mul_nonneg ht ht, norm_nonneg x.2]

omit [CompleteSpace R] in
theorem cubic_part (M : R) {x : R × R} (hfix : tmap G cj M x = x) :
    x.1 - (2 : ℝ) • G M = (2 : ℝ) • G (M * x.2) := by
  have e : x.1 = (2 : ℝ) • G (M * (1 + x.2)) := (congrArg Prod.fst hfix).symm
  rw [e, mul_add, mul_one, map_add, smul_add, add_sub_cancel_left]

include hγ hG hcj hμ hs in
omit [CompleteSpace R] in
theorem rem_small {M : R} (hM : ‖M‖ ≤ μ) {x : R × R} (hx : ‖x‖ ≤ 4 * γ * μ)
    (hfix : tmap G cj M x = x) : ‖x.1 - (2 : ℝ) • G M‖ ≤ 2 * γ * μ * (4 * γ * μ) ^ 2 := by
  rw [cubic_part M hfix]
  have hw := w_small hγ hcj hμ hs hx hfix
  refine (two_G hG _).trans ?_
  have h2 : ‖M * x.2‖ ≤ μ * (4 * γ * μ) ^ 2 :=
    (norm_mul_le _ _).trans (mul_le_mul hM hw (norm_nonneg _) hμ)
  have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hγ)
  linarith

omit [CompleteSpace R] in
theorem mode_odd {M : R} {x : R × R} (hfix : tmap G cj M x = x) :
    tmap G cj (-M) (-x.1, x.2) = (-x.1, x.2) := by
  have e1 : x.1 = (2 : ℝ) • G (M * (1 + x.2)) := (congrArg Prod.fst hfix).symm
  have e2 : x.2 = -((1 / 2 : ℝ) • (x.1 * cj x.1 + x.2 * x.2)) := (congrArg Prod.snd hfix).symm
  unfold tmap
  refine Prod.ext ?_ ?_
  · show (2 : ℝ) • G (-M * (1 + x.2)) = -x.1
    rw [neg_mul, map_neg, smul_neg, ← e1]
  · show -((1 / 2 : ℝ) • (-x.1 * cj (-x.1) + x.2 * x.2)) = x.2
    rw [map_neg, neg_mul_neg]
    exact e2.symm

omit [NormedAlgebra ℝ R] [CompleteSpace R] in
theorem norm_odd (x : R × R) : ‖((-x.1, x.2) : R × R)‖ = ‖x‖ := by
  rw [Prod.norm_def, Prod.norm_def]
  show max ‖-x.1‖ ‖x.2‖ = max ‖x.1‖ ‖x.2‖
  rw [norm_neg]

include hγ hG h1 hμ hs in
omit [CompleteSpace R] in
theorem shift_diff {M M' : R} {x' : R × R} (hx' : ‖x'‖ ≤ 4 * γ * μ) :
    ‖tmap G cj M x' - tmap G cj M' x'‖ ≤ 3 * γ * ‖M - M'‖ := by
  have hx2 : ‖x'.2‖ ≤ 4 * γ * μ := (norm_snd_le x').trans hx'
  have ht := gm_nonneg hγ hμ
  have e : (2 : ℝ) • G (M * (1 + x'.2)) - (2 : ℝ) • G (M' * (1 + x'.2)) =
      (2 : ℝ) • G ((M - M') * (1 + x'.2)) := by
    rw [← smul_sub, ← map_sub, ← sub_mul]
  have hf := first_norm hγ hG h1 (M - M') x'.2
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · show ‖(2 : ℝ) • G (M * (1 + x'.2)) - (2 : ℝ) • G (M' * (1 + x'.2))‖ ≤ 3 * γ * ‖M - M'‖
    rw [e]
    have h2 : ‖M - M'‖ * (1 + ‖x'.2‖) ≤ ‖M - M'‖ * (5 / 4) :=
      mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
    have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hγ)
    linarith [mul_nonneg hγ (norm_nonneg (M - M'))]
  · show ‖-((1 / 2 : ℝ) • (x'.1 * cj x'.1 + x'.2 * x'.2)) -
        -((1 / 2 : ℝ) • (x'.1 * cj x'.1 + x'.2 * x'.2))‖ ≤ 3 * γ * ‖M - M'‖
    rw [sub_self, norm_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) hγ) (norm_nonneg _)

include hγ hG hcj h1 hμ hs in
omit [CompleteSpace R] in
theorem mode_dep {M M' : R} (hM : ‖M‖ ≤ μ) {x x' : R × R} (hx : ‖x‖ ≤ 4 * γ * μ)
    (hx' : ‖x'‖ ≤ 4 * γ * μ) (hfix : tmap G cj M x = x) (hfix' : tmap G cj M' x' = x') :
    ‖x - x'‖ ≤ 6 * γ * ‖M - M'‖ := by
  have ht := gm_nonneg hγ hμ
  have hq : 8 * γ * μ < 1 := by linarith
  have h := QBIR76N194RestFixedPoint.fixed_point_dep (tmap G cj M) (tmap G cj M') hq
    (fun u v hu hv => tmap_lip hγ hG hcj hμ hM hu hv) hx hx' hfix hfix'
    (shift_diff hγ hG h1 hμ hs hx')
  have hpos : 0 < 1 - 8 * γ * μ := by linarith
  have h2 : 3 * γ * ‖M - M'‖ / (1 - 8 * γ * μ) ≤ 6 * γ * ‖M - M'‖ := by
    rw [div_le_iff₀ hpos]
    have hn : 0 ≤ γ * ‖M - M'‖ := mul_nonneg hγ (norm_nonneg _)
    linarith [mul_le_mul_of_nonneg_right hs hn]
  exact h.trans h2

include hγ hG hcj h1 hμ hs in
omit [CompleteSpace R] in
theorem w_dep {M M' : R} (hM : ‖M‖ ≤ μ) {x x' : R × R}
    (hx : ‖x‖ ≤ 4 * γ * μ) (hx' : ‖x'‖ ≤ 4 * γ * μ) (hfix : tmap G cj M x = x)
    (hfix' : tmap G cj M' x' = x') : ‖x.2 - x'.2‖ ≤ 32 * γ ^ 2 * μ * ‖M - M'‖ := by
  have ht := gm_nonneg hγ hμ
  have hx1 : ‖x.1‖ ≤ 4 * γ * μ := (norm_fst_le x).trans hx
  have hx1' : ‖x'.1‖ ≤ 4 * γ * μ := (norm_fst_le x').trans hx'
  have hw := w_small hγ hcj hμ hs hx hfix
  have hw' := w_small hγ hcj hμ hs hx' hfix'
  have hd := mode_dep hγ hG hcj h1 hμ hs hM hx hx' hfix hfix'
  have hd1 : ‖x.1 - x'.1‖ ≤ 6 * γ * ‖M - M'‖ := (norm_fst_le (x - x')).trans hd
  have e : x.2 - x'.2 = -((1 / 2 : ℝ) • (x.1 * cj x.1 + x.2 * x.2)) -
      -((1 / 2 : ℝ) • (x'.1 * cj x'.1 + x'.2 * x'.2)) := by
    have h2 : (tmap G cj M x).2 = x.2 := congrArg Prod.snd hfix
    have h2' : (tmap G cj M' x').2 = x'.2 := congrArg Prod.snd hfix'
    calc x.2 - x'.2 = (tmap G cj M x).2 - (tmap G cj M' x').2 := by rw [h2, h2']
      _ = _ := rfl
  have hq := quad_diff hcj x.1 x.2 x'.1 x'.2
  rw [← e] at hq
  set Δ := ‖x.2 - x'.2‖ with hΔ
  have hΔ0 : 0 ≤ Δ := norm_nonneg _
  have hp2 : (4 * γ * μ) ^ 2 ≤ 1 / 16 := by linarith [gm_sq hγ hμ hs]
  have a1 : (‖x.1‖ + ‖x'.1‖) * ‖x.1 - x'.1‖ ≤ (8 * γ * μ) * (6 * γ * ‖M - M'‖) :=
    mul_le_mul (by linarith) hd1 (norm_nonneg _) (by linarith)
  have a2 : (‖x.2‖ + ‖x'.2‖) * Δ ≤ (2 * (4 * γ * μ) ^ 2) * Δ :=
    mul_le_mul_of_nonneg_right (by linarith) hΔ0
  have hn : 0 ≤ γ ^ 2 * μ * ‖M - M'‖ := mul_nonneg (mul_nonneg (sq_nonneg γ) hμ) (norm_nonneg _)
  linarith [mul_le_mul_of_nonneg_right hp2 hΔ0]

include hγ hG hcj h1 hμ hs in
omit [CompleteSpace R] in
theorem rem_lip {M M' : R} (hM : ‖M‖ ≤ μ) (hM' : ‖M'‖ ≤ μ) {x x' : R × R}
    (hx : ‖x‖ ≤ 4 * γ * μ) (hx' : ‖x'‖ ≤ 4 * γ * μ) (hfix : tmap G cj M x = x)
    (hfix' : tmap G cj M' x' = x') :
    ‖(x.1 - (2 : ℝ) • G M) - (x'.1 - (2 : ℝ) • G M')‖ ≤ 96 * γ ^ 3 * μ ^ 2 * ‖M - M'‖ := by
  rw [cubic_part M hfix, cubic_part M' hfix']
  have ht := gm_nonneg hγ hμ
  have hw := w_small hγ hcj hμ hs hx hfix
  have hwd := w_dep hγ hG hcj h1 hμ hs hM hx hx' hfix hfix'
  have e0 : M * x.2 - M' * x'.2 = (M - M') * x.2 + M' * (x.2 - x'.2) := by
    rw [sub_mul, mul_sub]
    abel
  have e : (2 : ℝ) • G (M * x.2) - (2 : ℝ) • G (M' * x'.2) =
      (2 : ℝ) • G ((M - M') * x.2 + M' * (x.2 - x'.2)) := by
    rw [← smul_sub, ← map_sub, e0]
  rw [e]
  refine (two_G hG _).trans ?_
  have b1 : ‖(M - M') * x.2‖ ≤ ‖M - M'‖ * (4 * γ * μ) ^ 2 :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hw (norm_nonneg _))
  have b2 : ‖M' * (x.2 - x'.2)‖ ≤ μ * (32 * γ ^ 2 * μ * ‖M - M'‖) :=
    (norm_mul_le _ _).trans (mul_le_mul hM' hwd (norm_nonneg _) hμ)
  have b3 := norm_add_le ((M - M') * x.2) (M' * (x.2 - x'.2))
  have hn : 0 ≤ ‖M - M'‖ := norm_nonneg _
  have b4 : ‖(M - M') * x.2 + M' * (x.2 - x'.2)‖ ≤ 48 * γ ^ 2 * μ ^ 2 * ‖M - M'‖ := by
    linarith
  have b5 := mul_le_mul_of_nonneg_left b4 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hγ)
  linarith

end Ball

end QBIR77ModeFixedPoint

namespace QBIR77ModeEnergy

set_option maxHeartbeats 1000000


/-- The renormalized energy of a mode at the turning point. -/
noncomputable def Fm (k M U W : ℝ) : ℝ := M * U - k * W + M ^ 2 / (2 * k) - M ^ 4 / (8 * k ^ 3)

/-- Deviation of the scalar density from its local adiabatic value. -/
noncomputable def Pd (k M U : ℝ) : ℝ := U + M / k

/-- Deviation of `w` from its local adiabatic value. -/
noncomputable def Qd (k M W : ℝ) : ℝ := W + M ^ 2 / (2 * k ^ 2)

theorem Fm_eq {k M U W : ℝ} (hk : 0 < k) (hc : W ^ 2 + 2 * W + U ^ 2 = 0) :
    Fm k M U W = k / 2 * (Pd k M U ^ 2 + Qd k M W ^ 2 - Qd k M W * M ^ 2 / k ^ 2) := by
  have hk0 : k ≠ 0 := hk.ne'
  have e : Fm k M U W - k / 2 * (Pd k M U ^ 2 + Qd k M W ^ 2 - Qd k M W * M ^ 2 / k ^ 2) =
      -(k / 2) * (W ^ 2 + 2 * W + U ^ 2) := by
    have hr : k * k⁻¹ = 1 := mul_inv_cancel₀ hk0
    unfold Fm Pd Qd
    linear_combination (-(M * U + M ^ 2 * k⁻¹ / 2 - M ^ 4 * k⁻¹ ^ 3 / 8)) * hr
  rw [hc, mul_zero] at e
  linarith

theorem Qd_eq {k M U W : ℝ} (hk : 0 < k) (hc : W ^ 2 + 2 * W + U ^ 2 = 0) :
    Qd k M W = -(1 / 2) * Pd k M U * (Pd k M U - 2 * M / k) - 1 / 2 * W ^ 2 := by
  have hk0 : k ≠ 0 := hk.ne'
  have e : Qd k M W - (-(1 / 2) * Pd k M U * (Pd k M U - 2 * M / k) - 1 / 2 * W ^ 2) =
      1 / 2 * (W ^ 2 + 2 * W + U ^ 2) := by
    unfold Qd Pd
    ring
  rw [hc, mul_zero] at e
  linarith

/-- On the Bloch sphere `W ≤ 0`. -/
theorem W_nonpos {U W : ℝ} (hc : W ^ 2 + 2 * W + U ^ 2 = 0) : W ≤ 0 := by
  have a := sq_nonneg W
  have b := sq_nonneg U
  linarith

/-- On the Bloch sphere, `|W| ≤ U²` as long as `|W| ≤ 1`. -/
theorem W_le {U W : ℝ} (hc : W ^ 2 + 2 * W + U ^ 2 = 0) (hW : |W| ≤ 1) : |W| ≤ U ^ 2 := by
  have hW0 := W_nonpos hc
  rw [abs_of_nonpos hW0]
  have h1 : -1 ≤ W := (abs_le.1 hW).1
  have m1 : (W + 1) * W ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hW0
  have e : (W + 1) * W = W ^ 2 + W := by ring
  linarith

/-- A bound for `Q` by `P` and `U`. -/
theorem Qd_bound {k M U W : ℝ} (hk : 0 < k) (hc : W ^ 2 + 2 * W + U ^ 2 = 0) (hW : |W| ≤ 1) :
    |Qd k M W| ≤ 1 / 2 * |Pd k M U| * (|Pd k M U| + 2 * (1 / k) * |M|) + 1 / 2 * U ^ 4 := by
  rw [Qd_eq hk hc]
  have hWU := W_le hc hW
  have hW2 : W ^ 2 ≤ U ^ 4 := by
    have a : |W| ^ 2 ≤ (U ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg W) hWU 2
    have b : |W| ^ 2 = W ^ 2 := sq_abs W
    have c : (U ^ 2) ^ 2 = U ^ 4 := by ring
    linarith
  have e : 2 * M / k = 2 * (1 / k) * M := by ring
  rw [e]
  have t1 : |Pd k M U - 2 * (1 / k) * M| ≤ |Pd k M U| + 2 * (1 / k) * |M| := by
    have a := abs_sub (Pd k M U) (2 * (1 / k) * M)
    have b : |2 * (1 / k) * M| = 2 * (1 / k) * |M| := by
      rw [abs_mul, abs_of_pos (mul_pos two_pos (one_div_pos.2 hk))]
    linarith
  have t2 : |-(1 / 2) * Pd k M U * (Pd k M U - 2 * (1 / k) * M)| ≤
      1 / 2 * |Pd k M U| * (|Pd k M U| + 2 * (1 / k) * |M|) := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact mul_le_mul_of_nonneg_left t1 (mul_nonneg (by norm_num) (abs_nonneg _))
  have t3 : |1 / 2 * W ^ 2| = 1 / 2 * W ^ 2 := abs_of_nonneg (by positivity)
  have t4 := abs_sub (-(1 / 2) * Pd k M U * (Pd k M U - 2 * (1 / k) * M)) (1 / 2 * W ^ 2)
  linarith

/-- The energy bound. -/
theorem Fm_bound {k M U W : ℝ} (hk : 0 < k) (hc : W ^ 2 + 2 * W + U ^ 2 = 0) :
    |Fm k M U W| ≤ k / 2 * (Pd k M U ^ 2 + Qd k M W ^ 2 + |Qd k M W| * (1 / k ^ 2) * M ^ 2) := by
  rw [Fm_eq hk hc]
  have e : Qd k M W * M ^ 2 / k ^ 2 = Qd k M W * (1 / k ^ 2) * M ^ 2 := by ring
  rw [e, abs_mul, abs_of_pos (div_pos hk two_pos)]
  apply mul_le_mul_of_nonneg_left _ (div_pos hk two_pos).le
  have a := abs_sub (Pd k M U ^ 2 + Qd k M W ^ 2) (Qd k M W * (1 / k ^ 2) * M ^ 2)
  have b : |Pd k M U ^ 2 + Qd k M W ^ 2| = Pd k M U ^ 2 + Qd k M W ^ 2 :=
    abs_of_nonneg (by positivity)
  have c : |Qd k M W * (1 / k ^ 2) * M ^ 2| = |Qd k M W| * (1 / k ^ 2) * M ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_pos (one_div_pos.2 (pow_pos hk 2)), abs_of_nonneg (sq_nonneg M)]
  linarith

/-- Two points on the Bloch sphere: `|W - W'| ≤ |U - U'| |U + U'|`. -/
theorem W_diff {U W U' W' : ℝ} (hc : W ^ 2 + 2 * W + U ^ 2 = 0) (hc' : W' ^ 2 + 2 * W' + U' ^ 2 = 0)
    (hW : |W| ≤ 1 / 2) (hW' : |W'| ≤ 1 / 2) : |W - W'| ≤ |U - U'| * |U + U'| := by
  have e : (W - W') * (W + W' + 2) = -((U - U') * (U + U')) := by linear_combination hc - hc'
  have h1 : 1 ≤ W + W' + 2 := by
    have a := (abs_le.1 hW).1
    have b := (abs_le.1 hW').1
    linarith
  have e2 : |W - W'| * (W + W' + 2) = |U - U'| * |U + U'| := by
    rw [← abs_of_pos (by linarith : (0 : ℝ) < W + W' + 2), ← abs_mul, e, abs_neg, abs_mul]
  have e3 : |W - W'| ≤ |W - W'| * (W + W' + 2) := le_mul_of_one_le_right (abs_nonneg _) h1
  linarith

/-- The difference of `Q`. -/
theorem Qd_diff {k M U W M' U' W' : ℝ} (hk : 0 < k) (hc : W ^ 2 + 2 * W + U ^ 2 = 0)
    (hc' : W' ^ 2 + 2 * W' + U' ^ 2 = 0) :
    |Qd k M W - Qd k M' W'| ≤
      1 / 2 * |Pd k M U - Pd k M' U'| * |Pd k M U + Pd k M' U'| +
        1 / k * (|Pd k M U - Pd k M' U'| * |M| + |Pd k M' U'| * |M - M'|) +
        1 / 2 * |W - W'| * |W + W'| := by
  rw [Qd_eq hk hc, Qd_eq hk hc']
  set P := Pd k M U
  set P' := Pd k M' U'
  have hk0 : k ≠ 0 := hk.ne'
  have e : -(1 / 2) * P * (P - 2 * M / k) - 1 / 2 * W ^ 2 -
      (-(1 / 2) * P' * (P' - 2 * M' / k) - 1 / 2 * W' ^ 2) =
      -(1 / 2) * ((P - P') * (P + P')) + 1 / k * ((P - P') * M + P' * (M - M')) -
        1 / 2 * ((W - W') * (W + W')) := by
    ring
  rw [e]
  have hk1 : 0 < 1 / k := one_div_pos.2 hk
  have a1 : |-(1 / 2) * ((P - P') * (P + P'))| = 1 / 2 * |P - P'| * |P + P'| := by
    rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_mul, mul_assoc]
  have a2 : |1 / k * ((P - P') * M + P' * (M - M'))| ≤ 1 / k * (|P - P'| * |M| + |P'| * |M - M'|) := by
    rw [abs_mul, abs_of_pos hk1]
    apply mul_le_mul_of_nonneg_left _ hk1.le
    have b := abs_add_le ((P - P') * M) (P' * (M - M'))
    rw [abs_mul, abs_mul] at b
    exact b
  have a3 : |1 / 2 * ((W - W') * (W + W'))| = 1 / 2 * |W - W'| * |W + W'| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_mul, mul_assoc]
  have t1 := abs_add_le (-(1 / 2) * ((P - P') * (P + P'))) (1 / k * ((P - P') * M + P' * (M - M')))
  have t2 := abs_sub (-(1 / 2) * ((P - P') * (P + P')) + 1 / k * ((P - P') * M + P' * (M - M')))
    (1 / 2 * ((W - W') * (W + W')))
  linarith

/-- The difference of the energies. -/
theorem Fm_diff {k M U W M' U' W' : ℝ} (hk : 0 < k) (hc : W ^ 2 + 2 * W + U ^ 2 = 0)
    (hc' : W' ^ 2 + 2 * W' + U' ^ 2 = 0) :
    |Fm k M U W - Fm k M' U' W'| ≤
      k / 2 * (|Pd k M U - Pd k M' U'| * |Pd k M U + Pd k M' U'| +
        |Qd k M W - Qd k M' W'| * |Qd k M W + Qd k M' W'| +
        1 / k ^ 2 * (|Qd k M W - Qd k M' W'| * M ^ 2 + |Qd k M' W'| * |M ^ 2 - M' ^ 2|)) := by
  rw [Fm_eq hk hc, Fm_eq hk hc']
  set P := Pd k M U
  set P' := Pd k M' U'
  set Q := Qd k M W
  set Q' := Qd k M' W'
  have hk0 : k ≠ 0 := hk.ne'
  have e : k / 2 * (P ^ 2 + Q ^ 2 - Q * M ^ 2 / k ^ 2) - k / 2 * (P' ^ 2 + Q' ^ 2 - Q' * M' ^ 2 / k ^ 2) =
      k / 2 * ((P - P') * (P + P') + (Q - Q') * (Q + Q') -
        1 / k ^ 2 * ((Q - Q') * M ^ 2 + Q' * (M ^ 2 - M' ^ 2))) := by
    ring
  rw [e, abs_mul, abs_of_pos (div_pos hk two_pos)]
  apply mul_le_mul_of_nonneg_left _ (div_pos hk two_pos).le
  have hk2 : 0 < 1 / k ^ 2 := one_div_pos.2 (pow_pos hk 2)
  have a1 : |(P - P') * (P + P')| = |P - P'| * |P + P'| := abs_mul _ _
  have a2 : |(Q - Q') * (Q + Q')| = |Q - Q'| * |Q + Q'| := abs_mul _ _
  have a3 : |1 / k ^ 2 * ((Q - Q') * M ^ 2 + Q' * (M ^ 2 - M' ^ 2))| ≤
      1 / k ^ 2 * (|Q - Q'| * M ^ 2 + |Q'| * |M ^ 2 - M' ^ 2|) := by
    rw [abs_mul, abs_of_pos hk2]
    apply mul_le_mul_of_nonneg_left _ hk2.le
    have b := abs_add_le ((Q - Q') * M ^ 2) (Q' * (M ^ 2 - M' ^ 2))
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg M)] at b
    exact b
  have t1 := abs_add_le ((P - P') * (P + P')) ((Q - Q') * (Q + Q'))
  have t2 := abs_sub ((P - P') * (P + P') + (Q - Q') * (Q + Q'))
    (1 / k ^ 2 * ((Q - Q') * M ^ 2 + Q' * (M ^ 2 - M' ^ 2)))
  linarith

end QBIR77ModeEnergy

namespace QBIR77dEnvelope

set_option maxHeartbeats 2000000

open QBIR77ModeEnergy

/-- `U⁴ ≤ u⁴` from `|U| ≤ u`. -/
theorem pow4_le {U u : ℝ} (h : |U| ≤ u) : U ^ 4 ≤ u ^ 4 := by
  have a : |U| ^ 4 ≤ u ^ 4 := pow_le_pow_left₀ (abs_nonneg U) h 4
  have b : U ^ 4 = |U| ^ 4 := by
    have h2 := sq_abs U
    calc U ^ 4 = (U ^ 2) ^ 2 := by ring
      _ = (|U| ^ 2) ^ 2 := by rw [h2]
      _ = |U| ^ 4 := by ring
  linarith

/-- `X² ≤ x²` from `|X| ≤ x`. -/
theorem sq_le_of_abs {X x : ℝ} (h : |X| ≤ x) : X ^ 2 ≤ x ^ 2 := by
  have a : |X| ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (abs_nonneg X) h 2
  rw [sq_abs] at a
  exact a

/-- The bound of `Q` through the envelopes. -/
theorem Q_env {k M U W p μ u : ℝ} (hk : 0 < k) (hc : W ^ 2 + 2 * W + U ^ 2 = 0) (hW : |W| ≤ 1 / 4)
    (hP : |Pd k M U| ≤ p) (hM : |M| ≤ μ) (hU : |U| ≤ u) :
    |Qd k M W| ≤ 1 / 2 * p * (p + 2 * (1 / k) * μ) + 1 / 2 * u ^ 4 := by
  have hQ := Qd_bound (M := M) hk hc (by linarith)
  have hk1 : 0 < 1 / k := one_div_pos.2 hk
  have a : 1 / 2 * |Pd k M U| ≤ 1 / 2 * p := by linarith
  have b : |Pd k M U| + 2 * (1 / k) * |M| ≤ p + 2 * (1 / k) * μ := by
    have := mul_le_mul_of_nonneg_left hM (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hk1.le)
    linarith
  have c : 1 / 2 * |Pd k M U| * (|Pd k M U| + 2 * (1 / k) * |M|) ≤
      1 / 2 * p * (p + 2 * (1 / k) * μ) :=
    mul_le_mul a b (add_nonneg (abs_nonneg _) (mul_nonneg (mul_nonneg two_pos.le hk1.le) (abs_nonneg _)))
      (by have := abs_nonneg (Pd k M U); linarith)
  have d := pow4_le hU
  linarith

/-- **Envelope of the weighted energy of one mode.** -/
theorem env_bound {k M U W p μ u : ℝ} (hk : 0 < k) (hc : W ^ 2 + 2 * W + U ^ 2 = 0)
    (hW : |W| ≤ 1 / 4) (hP : |Pd k M U| ≤ p) (hM : |M| ≤ μ) (hU : |U| ≤ u) :
    2 * k ^ 2 * |Fm k M U W| ≤
      k ^ 3 * (p ^ 2 + (1 / 2 * p * (p + 2 * (1 / k) * μ) + 1 / 2 * u ^ 4) ^ 2 +
        (1 / 2 * p * (p + 2 * (1 / k) * μ) + 1 / 2 * u ^ 4) * (1 / k ^ 2) * μ ^ 2) := by
  set qq := 1 / 2 * p * (p + 2 * (1 / k) * μ) + 1 / 2 * u ^ 4 with hqq
  have hF := Fm_bound (M := M) hk hc
  have hQ : |Qd k M W| ≤ qq := Q_env hk hc hW hP hM hU
  have h1 : Pd k M U ^ 2 ≤ p ^ 2 := sq_le_of_abs hP
  have h2 : Qd k M W ^ 2 ≤ qq ^ 2 := sq_le_of_abs hQ
  have hk2 : 0 < 1 / k ^ 2 := one_div_pos.2 (pow_pos hk 2)
  have hM2 : M ^ 2 ≤ μ ^ 2 := sq_le_of_abs hM
  have h3 : |Qd k M W| * (1 / k ^ 2) * M ^ 2 ≤ qq * (1 / k ^ 2) * μ ^ 2 := by
    have a : |Qd k M W| * (1 / k ^ 2) ≤ qq * (1 / k ^ 2) := mul_le_mul_of_nonneg_right hQ hk2.le
    exact mul_le_mul a hM2 (sq_nonneg M) (mul_nonneg (le_trans (abs_nonneg _) hQ) hk2.le)
  have h4 : k / 2 * (Pd k M U ^ 2 + Qd k M W ^ 2 + |Qd k M W| * (1 / k ^ 2) * M ^ 2) ≤
      k / 2 * (p ^ 2 + qq ^ 2 + qq * (1 / k ^ 2) * μ ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (div_pos hk two_pos).le
  have h5 : 2 * k ^ 2 * |Fm k M U W| ≤ 2 * k ^ 2 * (k / 2 * (p ^ 2 + qq ^ 2 + qq * (1 / k ^ 2) * μ ^ 2)) :=
    mul_le_mul_of_nonneg_left (hF.trans h4) (by positivity)
  have e : 2 * k ^ 2 * (k / 2 * (p ^ 2 + qq ^ 2 + qq * (1 / k ^ 2) * μ ^ 2)) =
      k ^ 3 * (p ^ 2 + qq ^ 2 + qq * (1 / k ^ 2) * μ ^ 2) := by ring
  linarith

/-- **Envelope of the difference of the weighted energies.** -/
theorem env_diff {k M U W M' U' W' p μ u dp dμ du : ℝ} (hk : 0 < k)
    (hc : W ^ 2 + 2 * W + U ^ 2 = 0) (hc' : W' ^ 2 + 2 * W' + U' ^ 2 = 0)
    (hW : |W| ≤ 1 / 4) (hW' : |W'| ≤ 1 / 4)
    (hP : |Pd k M U| ≤ p) (hP' : |Pd k M' U'| ≤ p) (hM : |M| ≤ μ) (hM' : |M'| ≤ μ)
    (hU : |U| ≤ u) (hU' : |U'| ≤ u)
    (hdP : |Pd k M U - Pd k M' U'| ≤ dp) (hdM : |M - M'| ≤ dμ) (hdU : |U - U'| ≤ du) :
    2 * k ^ 2 * |Fm k M U W - Fm k M' U' W'| ≤
      k ^ 3 * (2 * p * dp +
        2 * (1 / 2 * p * (p + 2 * (1 / k) * μ) + 1 / 2 * u ^ 4) *
          (p * dp + 1 / k * (dp * μ + p * dμ) + 2 * u ^ 3 * du) +
        1 / k ^ 2 * ((p * dp + 1 / k * (dp * μ + p * dμ) + 2 * u ^ 3 * du) * μ ^ 2 +
          (1 / 2 * p * (p + 2 * (1 / k) * μ) + 1 / 2 * u ^ 4) * (2 * μ * dμ))) := by
  set qq := 1 / 2 * p * (p + 2 * (1 / k) * μ) + 1 / 2 * u ^ 4 with hqq
  set dq := p * dp + 1 / k * (dp * μ + p * dμ) + 2 * u ^ 3 * du with hdq
  have hk1 : 0 < 1 / k := one_div_pos.2 hk
  have hk2 : 0 < 1 / k ^ 2 := one_div_pos.2 (pow_pos hk 2)
  have hp0 : 0 ≤ p := le_trans (abs_nonneg _) hP
  have hμ0 : 0 ≤ μ := le_trans (abs_nonneg _) hM
  have hu0 : 0 ≤ u := le_trans (abs_nonneg _) hU
  have hdp0 : 0 ≤ dp := le_trans (abs_nonneg _) hdP
  have hdμ0 : 0 ≤ dμ := le_trans (abs_nonneg _) hdM
  have hdu0 : 0 ≤ du := le_trans (abs_nonneg _) hdU
  -- `W`
  have hWd := W_diff hc hc' (by linarith) (by linarith)
  have hUU : |U + U'| ≤ 2 * u := by have := abs_add_le U U'; linarith
  have hWd2 : |W - W'| ≤ du * (2 * u) :=
    hWd.trans (mul_le_mul hdU hUU (abs_nonneg _) hdu0)
  have hWu : |W| ≤ u ^ 2 := (W_le hc (by linarith)).trans (sq_le_of_abs hU)
  have hWu' : |W'| ≤ u ^ 2 := (W_le hc' (by linarith)).trans (sq_le_of_abs hU')
  have hWW : |W + W'| ≤ 2 * u ^ 2 := by have := abs_add_le W W'; linarith
  -- `Q`
  have hQd := Qd_diff (M := M) (M' := M') hk hc hc'
  have hPP : |Pd k M U + Pd k M' U'| ≤ 2 * p := by have := abs_add_le (Pd k M U) (Pd k M' U'); linarith
  have t1 : 1 / 2 * |Pd k M U - Pd k M' U'| * |Pd k M U + Pd k M' U'| ≤ 1 / 2 * dp * (2 * p) :=
    mul_le_mul (by linarith) hPP (abs_nonneg _) (by linarith)
  have t2 : 1 / k * (|Pd k M U - Pd k M' U'| * |M| + |Pd k M' U'| * |M - M'|) ≤
      1 / k * (dp * μ + p * dμ) := by
    apply mul_le_mul_of_nonneg_left _ hk1.le
    have a : |Pd k M U - Pd k M' U'| * |M| ≤ dp * μ := mul_le_mul hdP hM (abs_nonneg _) hdp0
    have b : |Pd k M' U'| * |M - M'| ≤ p * dμ := mul_le_mul hP' hdM (abs_nonneg _) hp0
    linarith
  have t3 : 1 / 2 * |W - W'| * |W + W'| ≤ 1 / 2 * (du * (2 * u)) * (2 * u ^ 2) :=
    mul_le_mul (by linarith) hWW (abs_nonneg _) (mul_nonneg (by norm_num) (mul_nonneg hdu0 (by linarith)))
  have e3 : 1 / 2 * dp * (2 * p) + 1 / k * (dp * μ + p * dμ) + 1 / 2 * (du * (2 * u)) * (2 * u ^ 2) = dq := by
    rw [hdq]
    ring
  have hdQ : |Qd k M W - Qd k M' W'| ≤ dq := by linarith
  have hQ : |Qd k M W| ≤ qq := Q_env hk hc hW hP hM hU
  have hQ' : |Qd k M' W'| ≤ qq := Q_env hk hc' hW' hP' hM' hU'
  have hQQ : |Qd k M W + Qd k M' W'| ≤ 2 * qq := by
    have := abs_add_le (Qd k M W) (Qd k M' W')
    linarith
  have hq0 : 0 ≤ qq := le_trans (abs_nonneg _) hQ
  have hdq0 : 0 ≤ dq := le_trans (abs_nonneg _) hdQ
  have hMM : |M ^ 2 - M' ^ 2| ≤ 2 * μ * dμ := by
    have e : M ^ 2 - M' ^ 2 = (M - M') * (M + M') := by ring
    rw [e, abs_mul]
    have a : |M + M'| ≤ 2 * μ := by have := abs_add_le M M'; linarith
    have b := mul_le_mul hdM a (abs_nonneg _) hdμ0
    linarith
  -- assemble
  have hF := Fm_diff (M := M) (M' := M') hk hc hc'
  have s1 : |Pd k M U - Pd k M' U'| * |Pd k M U + Pd k M' U'| ≤ dp * (2 * p) :=
    mul_le_mul hdP hPP (abs_nonneg _) hdp0
  have s2 : |Qd k M W - Qd k M' W'| * |Qd k M W + Qd k M' W'| ≤ dq * (2 * qq) :=
    mul_le_mul hdQ hQQ (abs_nonneg _) hdq0
  have s3 : |Qd k M W - Qd k M' W'| * M ^ 2 + |Qd k M' W'| * |M ^ 2 - M' ^ 2| ≤
      dq * μ ^ 2 + qq * (2 * μ * dμ) := by
    have a : |Qd k M W - Qd k M' W'| * M ^ 2 ≤ dq * μ ^ 2 :=
      mul_le_mul hdQ (sq_le_of_abs hM) (sq_nonneg _) hdq0
    have b : |Qd k M' W'| * |M ^ 2 - M' ^ 2| ≤ qq * (2 * μ * dμ) :=
      mul_le_mul hQ' hMM (abs_nonneg _) hq0
    linarith
  have s4 : 1 / k ^ 2 * (|Qd k M W - Qd k M' W'| * M ^ 2 + |Qd k M' W'| * |M ^ 2 - M' ^ 2|) ≤
      1 / k ^ 2 * (dq * μ ^ 2 + qq * (2 * μ * dμ)) := mul_le_mul_of_nonneg_left s3 hk2.le
  have h4 : k / 2 * (|Pd k M U - Pd k M' U'| * |Pd k M U + Pd k M' U'| +
        |Qd k M W - Qd k M' W'| * |Qd k M W + Qd k M' W'| +
        1 / k ^ 2 * (|Qd k M W - Qd k M' W'| * M ^ 2 + |Qd k M' W'| * |M ^ 2 - M' ^ 2|)) ≤
      k / 2 * (dp * (2 * p) + dq * (2 * qq) + 1 / k ^ 2 * (dq * μ ^ 2 + qq * (2 * μ * dμ))) :=
    mul_le_mul_of_nonneg_left (by linarith) (div_pos hk two_pos).le
  have h5 := mul_le_mul_of_nonneg_left (hF.trans h4) (by positivity : (0 : ℝ) ≤ 2 * k ^ 2)
  have e : 2 * k ^ 2 * (k / 2 * (dp * (2 * p) + dq * (2 * qq) + 1 / k ^ 2 * (dq * μ ^ 2 + qq * (2 * μ * dμ)))) =
      k ^ 3 * (2 * p * dp + 2 * qq * dq + 1 / k ^ 2 * (dq * μ ^ 2 + qq * (2 * μ * dμ))) := by ring
  linarith

end QBIR77dEnvelope


/- N199c5e (E4, Energie, Teil 5): the envelopes of N199c5d scale like `m²`.
   If the deviation, the mass value and `U` are `m` times hat bounds (`0 ≤ m ≤ 1`), then
     `2k² |F| ≤ m² k³ (p̂² + q̂² + q̂ μ̂²/k²)`,   `q̂ = ½ p̂ (p̂ + 2μ̂/k) + ½ û⁴`,
   and the same for differences with `d̂q = p̂ d̂p + (d̂p μ̂ + p̂ d̂μ)/k + 2û³ d̂u`. This is what makes
   `e = E/m²` bounded and Lipschitz uniformly in the mass. -/
namespace QBIR77eScaledEnvelope

set_option maxHeartbeats 2000000

open QBIR77ModeEnergy QBIR77dEnvelope

/-- `q` scales like `m²`. -/
theorem q_scale {k m p μ u : ℝ} (_hk : 0 < k) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (_hp : 0 ≤ p) (_hμ : 0 ≤ μ)
    (_hu : 0 ≤ u) :
    1 / 2 * (m * p) * (m * p + 2 * (1 / k) * (m * μ)) + 1 / 2 * (m * u) ^ 4 ≤
      m ^ 2 * (1 / 2 * p * (p + 2 * (1 / k) * μ) + 1 / 2 * u ^ 4) := by
  have hm2 : m ^ 2 ≤ 1 := by
    have := mul_le_mul hm1 hm1 hm0 zero_le_one
    rw [one_mul] at this
    calc m ^ 2 = m * m := sq m
      _ ≤ 1 := this
  have e1 : 1 / 2 * (m * p) * (m * p + 2 * (1 / k) * (m * μ)) =
      m ^ 2 * (1 / 2 * p * (p + 2 * (1 / k) * μ)) := by ring
  have e2 : 1 / 2 * (m * u) ^ 4 = m ^ 2 * (m ^ 2 * (1 / 2 * u ^ 4)) := by ring
  have h4 : 0 ≤ 1 / 2 * u ^ 4 := by positivity
  have a : m ^ 2 * (1 / 2 * u ^ 4) ≤ 1 * (1 / 2 * u ^ 4) := mul_le_mul_of_nonneg_right hm2 h4
  have b : m ^ 2 * (m ^ 2 * (1 / 2 * u ^ 4)) ≤ m ^ 2 * (1 / 2 * u ^ 4) :=
    mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg m)
  rw [e1, e2]
  have e3 : m ^ 2 * (1 / 2 * p * (p + 2 * (1 / k) * μ) + 1 / 2 * u ^ 4) =
      m ^ 2 * (1 / 2 * p * (p + 2 * (1 / k) * μ)) + m ^ 2 * (1 / 2 * u ^ 4) := by ring
  linarith

/-- **Scaled envelope of the weighted energy.** -/
theorem env_scaled {k m M U W p μ u : ℝ} (hk : 0 < k) (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (hc : W ^ 2 + 2 * W + U ^ 2 = 0) (hW : |W| ≤ 1 / 4) (hP : |Pd k M U| ≤ m * p)
    (hM : |M| ≤ m * μ) (hU : |U| ≤ m * u) (hp : 0 ≤ p) (hμ : 0 ≤ μ) (hu : 0 ≤ u) :
    2 * k ^ 2 * |Fm k M U W| ≤
      m ^ 2 * (k ^ 3 * (p ^ 2 + (1 / 2 * p * (p + 2 * (1 / k) * μ) + 1 / 2 * u ^ 4) ^ 2 +
        (1 / 2 * p * (p + 2 * (1 / k) * μ) + 1 / 2 * u ^ 4) * (1 / k ^ 2) * μ ^ 2)) := by
  have hE := env_bound hk hc hW hP hM hU
  set Q := 1 / 2 * (m * p) * (m * p + 2 * (1 / k) * (m * μ)) + 1 / 2 * (m * u) ^ 4 with hQ
  set q := 1 / 2 * p * (p + 2 * (1 / k) * μ) + 1 / 2 * u ^ 4 with hq
  have hk1 : 0 < 1 / k := one_div_pos.2 hk
  have hk2 : 0 < 1 / k ^ 2 := one_div_pos.2 (pow_pos hk 2)
  have hq0 : 0 ≤ q := by
    rw [hq]
    have a : 0 ≤ p + 2 * (1 / k) * μ := by
      have := mul_nonneg (mul_nonneg two_pos.le hk1.le) hμ
      linarith
    exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hp) a) (by positivity)
  have hQ0 : 0 ≤ Q := by
    rw [hQ]
    have a : 0 ≤ m * p + 2 * (1 / k) * (m * μ) := by
      have := mul_nonneg (mul_nonneg two_pos.le hk1.le) (mul_nonneg hm0 hμ)
      have := mul_nonneg hm0 hp
      linarith
    exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg hm0 hp)) a) (by positivity)
  have hQq : Q ≤ m ^ 2 * q := q_scale hk hm0 hm1 hp hμ hu
  have hm2 : m ^ 2 ≤ 1 := by
    have := mul_le_mul hm1 hm1 hm0 zero_le_one
    rw [one_mul] at this
    calc m ^ 2 = m * m := sq m
      _ ≤ 1 := this
  have hm20 : 0 ≤ m ^ 2 := sq_nonneg m
  -- the three terms
  have t1 : (m * p) ^ 2 = m ^ 2 * p ^ 2 := by ring
  have t2 : Q ^ 2 ≤ m ^ 2 * q ^ 2 := by
    have a : Q ^ 2 ≤ (m ^ 2 * q) ^ 2 := pow_le_pow_left₀ hQ0 hQq 2
    have b : (m ^ 2 * q) ^ 2 = m ^ 2 * (m ^ 2 * q ^ 2) := by ring
    have c : m ^ 2 * (m ^ 2 * q ^ 2) ≤ m ^ 2 * (1 * q ^ 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm2 (sq_nonneg q)) hm20
    linarith
  have t3 : Q * (1 / k ^ 2) * (m * μ) ^ 2 ≤ m ^ 2 * (q * (1 / k ^ 2) * μ ^ 2) := by
    have a : Q * (1 / k ^ 2) * (m * μ) ^ 2 ≤ m ^ 2 * q * (1 / k ^ 2) * (m * μ) ^ 2 := by
      have := mul_le_mul_of_nonneg_right hQq hk2.le
      exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
    have b : m ^ 2 * q * (1 / k ^ 2) * (m * μ) ^ 2 = m ^ 2 * (m ^ 2 * (q * (1 / k ^ 2) * μ ^ 2)) := by
      ring
    have c0 : 0 ≤ q * (1 / k ^ 2) * μ ^ 2 := mul_nonneg (mul_nonneg hq0 hk2.le) (sq_nonneg μ)
    have c : m ^ 2 * (m ^ 2 * (q * (1 / k ^ 2) * μ ^ 2)) ≤ m ^ 2 * (1 * (q * (1 / k ^ 2) * μ ^ 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm2 c0) hm20
    linarith
  have hk3 : 0 ≤ k ^ 3 := (pow_pos hk 3).le
  have s : k ^ 3 * ((m * p) ^ 2 + Q ^ 2 + Q * (1 / k ^ 2) * (m * μ) ^ 2) ≤
      k ^ 3 * (m ^ 2 * (p ^ 2 + q ^ 2 + q * (1 / k ^ 2) * μ ^ 2)) := by
    apply mul_le_mul_of_nonneg_left _ hk3
    have e : m ^ 2 * (p ^ 2 + q ^ 2 + q * (1 / k ^ 2) * μ ^ 2) =
        m ^ 2 * p ^ 2 + m ^ 2 * q ^ 2 + m ^ 2 * (q * (1 / k ^ 2) * μ ^ 2) := by ring
    linarith
  have e : k ^ 3 * (m ^ 2 * (p ^ 2 + q ^ 2 + q * (1 / k ^ 2) * μ ^ 2)) =
      m ^ 2 * (k ^ 3 * (p ^ 2 + q ^ 2 + q * (1 / k ^ 2) * μ ^ 2)) := by ring
  linarith


/-- `dq` scales like `m²`. -/
theorem dq_scale {k m p μ u dp dμ du : ℝ} (_hk : 0 < k) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (hu : 0 ≤ u)
    (hdu : 0 ≤ du) :
    (m * p) * (m * dp) + 1 / k * ((m * dp) * (m * μ) + (m * p) * (m * dμ)) + 2 * (m * u) ^ 3 * (m * du) ≤
      m ^ 2 * (p * dp + 1 / k * (dp * μ + p * dμ) + 2 * u ^ 3 * du) := by
  have hm2 : m ^ 2 ≤ 1 := by
    have := mul_le_mul hm1 hm1 hm0 zero_le_one
    rw [one_mul] at this
    calc m ^ 2 = m * m := sq m
      _ ≤ 1 := this
  have h0 : 0 ≤ 2 * u ^ 3 * du := mul_nonneg (mul_nonneg two_pos.le (pow_nonneg hu 3)) hdu
  have a : m ^ 2 * (m ^ 2 * (2 * u ^ 3 * du)) ≤ m ^ 2 * (1 * (2 * u ^ 3 * du)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm2 h0) (sq_nonneg m)
  have e1 : (m * p) * (m * dp) + 1 / k * ((m * dp) * (m * μ) + (m * p) * (m * dμ)) +
      2 * (m * u) ^ 3 * (m * du) =
      m ^ 2 * (p * dp + 1 / k * (dp * μ + p * dμ)) + m ^ 2 * (m ^ 2 * (2 * u ^ 3 * du)) := by ring
  have e2 : m ^ 2 * (p * dp + 1 / k * (dp * μ + p * dμ) + 2 * u ^ 3 * du) =
      m ^ 2 * (p * dp + 1 / k * (dp * μ + p * dμ)) + m ^ 2 * (1 * (2 * u ^ 3 * du)) := by ring
  linarith

/-- **Scaled envelope of the difference of the weighted energies.** -/
theorem env_diff_scaled {k m M U W M' U' W' p μ u dp dμ du : ℝ} (hk : 0 < k) (hm0 : 0 ≤ m)
    (hm1 : m ≤ 1) (hc : W ^ 2 + 2 * W + U ^ 2 = 0) (hc' : W' ^ 2 + 2 * W' + U' ^ 2 = 0)
    (hW : |W| ≤ 1 / 4) (hW' : |W'| ≤ 1 / 4)
    (hP : |Pd k M U| ≤ m * p) (hP' : |Pd k M' U'| ≤ m * p) (hM : |M| ≤ m * μ) (hM' : |M'| ≤ m * μ)
    (hU : |U| ≤ m * u) (hU' : |U'| ≤ m * u)
    (hdP : |Pd k M U - Pd k M' U'| ≤ m * dp) (hdM : |M - M'| ≤ m * dμ) (hdU : |U - U'| ≤ m * du)
    (hp : 0 ≤ p) (hμ : 0 ≤ μ) (hu : 0 ≤ u) (hdp : 0 ≤ dp) (hdμ : 0 ≤ dμ) (hdu : 0 ≤ du) :
    2 * k ^ 2 * |Fm k M U W - Fm k M' U' W'| ≤
      m ^ 2 * (k ^ 3 * (2 * p * dp +
        2 * (1 / 2 * p * (p + 2 * (1 / k) * μ) + 1 / 2 * u ^ 4) *
          (p * dp + 1 / k * (dp * μ + p * dμ) + 2 * u ^ 3 * du) +
        1 / k ^ 2 * ((p * dp + 1 / k * (dp * μ + p * dμ) + 2 * u ^ 3 * du) * μ ^ 2 +
          (1 / 2 * p * (p + 2 * (1 / k) * μ) + 1 / 2 * u ^ 4) * (2 * μ * dμ)))) := by
  have hE := env_diff hk hc hc' hW hW' hP hP' hM hM' hU hU' hdP hdM hdU
  set Q := 1 / 2 * (m * p) * (m * p + 2 * (1 / k) * (m * μ)) + 1 / 2 * (m * u) ^ 4 with hQ
  set q := 1 / 2 * p * (p + 2 * (1 / k) * μ) + 1 / 2 * u ^ 4 with hq
  set DQ := (m * p) * (m * dp) + 1 / k * ((m * dp) * (m * μ) + (m * p) * (m * dμ)) +
    2 * (m * u) ^ 3 * (m * du) with hDQ
  set dq := p * dp + 1 / k * (dp * μ + p * dμ) + 2 * u ^ 3 * du with hdq
  have hk1 : 0 < 1 / k := one_div_pos.2 hk
  have hk2 : 0 < 1 / k ^ 2 := one_div_pos.2 (pow_pos hk 2)
  have hm2 : m ^ 2 ≤ 1 := by
    have := mul_le_mul hm1 hm1 hm0 zero_le_one
    rw [one_mul] at this
    calc m ^ 2 = m * m := sq m
      _ ≤ 1 := this
  have hm20 : 0 ≤ m ^ 2 := sq_nonneg m
  have hq0 : 0 ≤ q := by
    rw [hq]
    have a : 0 ≤ p + 2 * (1 / k) * μ := by
      have := mul_nonneg (mul_nonneg two_pos.le hk1.le) hμ
      linarith
    exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hp) a) (by positivity)
  have hQ0 : 0 ≤ Q := by
    rw [hQ]
    have a : 0 ≤ m * p + 2 * (1 / k) * (m * μ) := by
      have := mul_nonneg (mul_nonneg two_pos.le hk1.le) (mul_nonneg hm0 hμ)
      have := mul_nonneg hm0 hp
      linarith
    exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg hm0 hp)) a) (by positivity)
  have hdq0 : 0 ≤ dq := by
    rw [hdq]
    have a : 0 ≤ 1 / k * (dp * μ + p * dμ) :=
      mul_nonneg hk1.le (add_nonneg (mul_nonneg hdp hμ) (mul_nonneg hp hdμ))
    have b : 0 ≤ 2 * u ^ 3 * du := mul_nonneg (mul_nonneg two_pos.le (pow_nonneg hu 3)) hdu
    have c := mul_nonneg hp hdp
    linarith
  have hDQ0 : 0 ≤ DQ := by
    rw [hDQ]
    have a : 0 ≤ 1 / k * ((m * dp) * (m * μ) + (m * p) * (m * dμ)) :=
      mul_nonneg hk1.le (add_nonneg (mul_nonneg (mul_nonneg hm0 hdp) (mul_nonneg hm0 hμ))
        (mul_nonneg (mul_nonneg hm0 hp) (mul_nonneg hm0 hdμ)))
    have b : 0 ≤ 2 * (m * u) ^ 3 * (m * du) :=
      mul_nonneg (mul_nonneg two_pos.le (pow_nonneg (mul_nonneg hm0 hu) 3)) (mul_nonneg hm0 hdu)
    have c := mul_nonneg (mul_nonneg hm0 hp) (mul_nonneg hm0 hdp)
    linarith
  have hQq : Q ≤ m ^ 2 * q := q_scale hk hm0 hm1 hp hμ hu
  have hDq : DQ ≤ m ^ 2 * dq := dq_scale hk hm0 hm1 hu hdu
  -- three terms
  have t1 : 2 * (m * p) * (m * dp) = m ^ 2 * (2 * p * dp) := by ring
  have t2 : 2 * Q * DQ ≤ m ^ 2 * (2 * q * dq) := by
    have a : 2 * Q * DQ ≤ 2 * (m ^ 2 * q) * (m ^ 2 * dq) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hQq two_pos.le) hDq hDQ0
        (mul_nonneg two_pos.le (mul_nonneg hm20 hq0))
    have b : 2 * (m ^ 2 * q) * (m ^ 2 * dq) = m ^ 2 * (m ^ 2 * (2 * q * dq)) := by ring
    have c0 : 0 ≤ 2 * q * dq := mul_nonneg (mul_nonneg two_pos.le hq0) hdq0
    have c : m ^ 2 * (m ^ 2 * (2 * q * dq)) ≤ m ^ 2 * (1 * (2 * q * dq)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm2 c0) hm20
    linarith
  have t3 : 1 / k ^ 2 * (DQ * (m * μ) ^ 2 + Q * (2 * (m * μ) * (m * dμ))) ≤
      m ^ 2 * (1 / k ^ 2 * (dq * μ ^ 2 + q * (2 * μ * dμ))) := by
    have a : DQ * (m * μ) ^ 2 ≤ m ^ 2 * dq * (m * μ) ^ 2 := mul_le_mul_of_nonneg_right hDq (sq_nonneg _)
    have b : Q * (2 * (m * μ) * (m * dμ)) ≤ m ^ 2 * q * (2 * (m * μ) * (m * dμ)) :=
      mul_le_mul_of_nonneg_right hQq
        (mul_nonneg (mul_nonneg two_pos.le (mul_nonneg hm0 hμ)) (mul_nonneg hm0 hdμ))
    have e : m ^ 2 * dq * (m * μ) ^ 2 + m ^ 2 * q * (2 * (m * μ) * (m * dμ)) =
        m ^ 2 * (m ^ 2 * (dq * μ ^ 2 + q * (2 * μ * dμ))) := by ring
    have c0 : 0 ≤ dq * μ ^ 2 + q * (2 * μ * dμ) :=
      add_nonneg (mul_nonneg hdq0 (sq_nonneg μ)) (mul_nonneg hq0 (mul_nonneg (mul_nonneg two_pos.le hμ) hdμ))
    have c : m ^ 2 * (m ^ 2 * (dq * μ ^ 2 + q * (2 * μ * dμ))) ≤ m ^ 2 * (1 * (dq * μ ^ 2 + q * (2 * μ * dμ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm2 c0) hm20
    have d : DQ * (m * μ) ^ 2 + Q * (2 * (m * μ) * (m * dμ)) ≤ m ^ 2 * (dq * μ ^ 2 + q * (2 * μ * dμ)) := by
      linarith
    have f := mul_le_mul_of_nonneg_left d hk2.le
    have g : 1 / k ^ 2 * (m ^ 2 * (dq * μ ^ 2 + q * (2 * μ * dμ))) =
        m ^ 2 * (1 / k ^ 2 * (dq * μ ^ 2 + q * (2 * μ * dμ))) := by ring
    linarith
  have hk3 : 0 ≤ k ^ 3 := (pow_pos hk 3).le
  have s : k ^ 3 * (2 * (m * p) * (m * dp) + 2 * Q * DQ +
        1 / k ^ 2 * (DQ * (m * μ) ^ 2 + Q * (2 * (m * μ) * (m * dμ)))) ≤
      k ^ 3 * (m ^ 2 * (2 * p * dp + 2 * q * dq + 1 / k ^ 2 * (dq * μ ^ 2 + q * (2 * μ * dμ)))) := by
    apply mul_le_mul_of_nonneg_left _ hk3
    have e : m ^ 2 * (2 * p * dp + 2 * q * dq + 1 / k ^ 2 * (dq * μ ^ 2 + q * (2 * μ * dμ))) =
        m ^ 2 * (2 * p * dp) + m ^ 2 * (2 * q * dq) + m ^ 2 * (1 / k ^ 2 * (dq * μ ^ 2 + q * (2 * μ * dμ))) := by
      ring
    linarith
  have e : k ^ 3 * (m ^ 2 * (2 * p * dp + 2 * q * dq + 1 / k ^ 2 * (dq * μ ^ 2 + q * (2 * μ * dμ)))) =
      m ^ 2 * (k ^ 3 * (2 * p * dp + 2 * q * dq + 1 / k ^ 2 * (dq * μ ^ 2 + q * (2 * μ * dμ)))) := by ring
  linarith

end QBIR77eScaledEnvelope


/- N199c5f (E4, Energie, Teil 6): the envelope of one mode in the summable form.
   With `t = 1/κ`, `k = κ/2` (so `k t = 1/2`) and hat bounds `|P| ≤ m t² π`, `|M| ≤ m A`,
   `|U| ≤ m t (t π + 2A)`, `0 ≤ π ≤ Pz`, `t ≤ 1`:
     `2k² |F| ≤ m² (t π Pz/8 + t³ Σ²/8 + t² Σ A²/2)`,   `Σ = ½ Pz (Pz + 4A) + ½ (Pz + 2A)⁴`.
   For the modes `π_n = α t_n + 4 ρ̂_n` with summable `ρ̂_n` (cubic remainder of N194l), so the
   right side is summable: `Σ t_n² ≤ 1/4` (N194p `kap_sum`). The trick `k³ t³ = 1/8` avoids all
   divisions. -/
namespace QBIR77fModeEnvelope

set_option maxHeartbeats 2000000

open QBIR77ModeEnergy QBIR77dEnvelope QBIR77eScaledEnvelope

/-- The weighted energy of one mode in summable form. -/
theorem mode_env_real {k t m M U W π Pz A : ℝ} (hk : 0 < k) (ht : 0 < t) (ht1 : t ≤ 1)
    (hkt : k * t = 1 / 2) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (hc : W ^ 2 + 2 * W + U ^ 2 = 0)
    (hW : |W| ≤ 1 / 4) (hπ : 0 ≤ π) (hπPz : π ≤ Pz) (hA : 0 ≤ A)
    (hP : |Pd k M U| ≤ m * (t ^ 2 * π)) (hM : |M| ≤ m * A) (hU : |U| ≤ m * (t * (t * π + 2 * A))) :
    2 * k ^ 2 * |Fm k M U W| ≤
      m ^ 2 * (t * π * Pz / 8 + t ^ 3 * (1 / 2 * Pz * (Pz + 4 * A) + 1 / 2 * (Pz + 2 * A) ^ 4) ^ 2 / 8 +
        t ^ 2 * (1 / 2 * Pz * (Pz + 4 * A) + 1 / 2 * (Pz + 2 * A) ^ 4) * A ^ 2 / 2) := by
  have hp0 : 0 ≤ t ^ 2 * π := mul_nonneg (sq_nonneg t) hπ
  have hu0 : 0 ≤ t * (t * π + 2 * A) := mul_nonneg ht.le (by have := mul_nonneg ht.le hπ; linarith)
  have hE := env_scaled hk hm0 hm1 hc hW hP hM hU hp0 hA hu0
  have hk1 : 1 / k = 2 * t := by
    have hk0 : k ≠ 0 := hk.ne'
    rw [div_eq_iff hk0]
    linarith
  have hk2 : 1 / k ^ 2 = 4 * t ^ 2 := by
    rw [← one_div_pow, hk1]
    ring
  rw [hk1, hk2] at hE
  have hk3 : k ^ 3 * t ^ 3 = 1 / 8 := by
    rw [← mul_pow, hkt]
    norm_num
  set σ := 1 / 2 * π * (t * π + 4 * A) + 1 / 2 * t * (t * π + 2 * A) ^ 4 with hσ
  set Sb := 1 / 2 * Pz * (Pz + 4 * A) + 1 / 2 * (Pz + 2 * A) ^ 4 with hSb
  have hq : 1 / 2 * (t ^ 2 * π) * (t ^ 2 * π + 2 * (2 * t) * A) + 1 / 2 * (t * (t * π + 2 * A)) ^ 4 =
      t ^ 3 * σ := by
    rw [hσ]
    ring
  rw [hq] at hE
  have e1 : k ^ 3 * ((t ^ 2 * π) ^ 2 + (t ^ 3 * σ) ^ 2 + t ^ 3 * σ * (4 * t ^ 2) * A ^ 2) =
      (k ^ 3 * t ^ 3) * (t * π ^ 2 + t ^ 3 * σ ^ 2 + 4 * t ^ 2 * σ * A ^ 2) := by ring
  rw [e1, hk3] at hE
  -- `σ ≤ Sb`
  have hPz0 : 0 ≤ Pz := le_trans hπ hπPz
  have hσ0 : 0 ≤ σ := by
    rw [hσ]
    have a : 0 ≤ t * π + 4 * A := by have := mul_nonneg ht.le hπ; linarith
    have b : 0 ≤ (t * π + 2 * A) ^ 4 := by positivity
    have c := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hπ) a
    have d := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) ht.le) b
    linarith
  have htπ : t * π ≤ Pz := by
    have := mul_le_mul ht1 hπPz hπ zero_le_one
    linarith
  have hσS : σ ≤ Sb := by
    rw [hσ, hSb]
    have a : 1 / 2 * π * (t * π + 4 * A) ≤ 1 / 2 * Pz * (Pz + 4 * A) :=
      mul_le_mul (by linarith) (by linarith) (by have := mul_nonneg ht.le hπ; linarith) (by linarith)
    have b0 : 0 ≤ t * π + 2 * A := by have := mul_nonneg ht.le hπ; linarith
    have b1 : (t * π + 2 * A) ^ 4 ≤ (Pz + 2 * A) ^ 4 := pow_le_pow_left₀ b0 (by linarith) 4
    have b2 : t * (t * π + 2 * A) ^ 4 ≤ 1 * (Pz + 2 * A) ^ 4 :=
      mul_le_mul ht1 b1 (by positivity) zero_le_one
    linarith
  -- three terms
  have s1 : t * π ^ 2 ≤ t * π * Pz := by
    have := mul_le_mul_of_nonneg_left hπPz (mul_nonneg ht.le hπ)
    have e : t * π * π = t * π ^ 2 := by ring
    linarith
  have s2 : t ^ 3 * σ ^ 2 ≤ t ^ 3 * Sb ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hσ0 hσS 2) (pow_nonneg ht.le 3)
  have s3 : 4 * t ^ 2 * σ * A ^ 2 ≤ 4 * t ^ 2 * Sb * A ^ 2 := by
    have a := mul_le_mul_of_nonneg_left hσS (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sq_nonneg t))
    exact mul_le_mul_of_nonneg_right a (sq_nonneg A)
  have s4 : 1 / 8 * (t * π ^ 2 + t ^ 3 * σ ^ 2 + 4 * t ^ 2 * σ * A ^ 2) ≤
      t * π * Pz / 8 + t ^ 3 * Sb ^ 2 / 8 + t ^ 2 * Sb * A ^ 2 / 2 := by linarith
  have s5 := mul_le_mul_of_nonneg_left s4 (sq_nonneg m)
  linarith

end QBIR77fModeEnvelope

#print axioms QBIR77Growth.sqrt_shift
#print axioms QBIR77Growth.growth
#print axioms QBIR77ModeFixedPoint.two_G
#print axioms QBIR77ModeFixedPoint.one_add_le
#print axioms QBIR77ModeFixedPoint.first_norm
#print axioms QBIR77ModeFixedPoint.quad_norm
#print axioms QBIR77ModeFixedPoint.first_diff
#print axioms QBIR77ModeFixedPoint.quad_diff
#print axioms QBIR77ModeFixedPoint.gm_nonneg
#print axioms QBIR77ModeFixedPoint.gm_sq
#print axioms QBIR77ModeFixedPoint.tmap_maps
#print axioms QBIR77ModeFixedPoint.tmap_lip
#print axioms QBIR77ModeFixedPoint.mode_fixed
#print axioms QBIR77ModeFixedPoint.w_small
#print axioms QBIR77ModeFixedPoint.cubic_part
#print axioms QBIR77ModeFixedPoint.rem_small
#print axioms QBIR77ModeFixedPoint.mode_odd
#print axioms QBIR77ModeFixedPoint.norm_odd
#print axioms QBIR77ModeFixedPoint.shift_diff
#print axioms QBIR77ModeFixedPoint.mode_dep
#print axioms QBIR77ModeFixedPoint.w_dep
#print axioms QBIR77ModeFixedPoint.rem_lip
#print axioms QBIR77ModeEnergy.Fm_eq
#print axioms QBIR77ModeEnergy.Qd_eq
#print axioms QBIR77ModeEnergy.W_nonpos
#print axioms QBIR77ModeEnergy.W_le
#print axioms QBIR77ModeEnergy.Qd_bound
#print axioms QBIR77ModeEnergy.Fm_bound
#print axioms QBIR77ModeEnergy.W_diff
#print axioms QBIR77ModeEnergy.Qd_diff
#print axioms QBIR77ModeEnergy.Fm_diff
#print axioms QBIR77dEnvelope.pow4_le
#print axioms QBIR77dEnvelope.sq_le_of_abs
#print axioms QBIR77dEnvelope.Q_env
#print axioms QBIR77dEnvelope.env_bound
#print axioms QBIR77dEnvelope.env_diff
#print axioms QBIR77eScaledEnvelope.q_scale
#print axioms QBIR77eScaledEnvelope.env_scaled
#print axioms QBIR77eScaledEnvelope.dq_scale
#print axioms QBIR77eScaledEnvelope.env_diff_scaled
#print axioms QBIR77fModeEnvelope.mode_env_real

namespace QBIR78N1090ModeFlow
open Set Filter MeasureTheory
open scoped Topology BigOperators Interval
set_option maxHeartbeats 4000000

/-! ### Integrals from 0 to t, for both signs of t -/

/-- A bound for the integral from 0 to t by the integral of a majorant over the distance |t|. -/
theorem int_abs {g h : ℝ → ℝ} (ch : Continuous h) {t : ℝ} (b : ∀ s, |s| ≤ |t| → |g s| ≤ h |s|) :
    |∫ s in (0 : ℝ)..t, g s| ≤ ∫ s in (0 : ℝ)..|t|, h s := by
  have key : ∀ f : ℝ → ℝ, (∀ s, |s| ≤ |t| → |f s| ≤ h |s|) →
      |∫ s in (0 : ℝ)..|t|, f s| ≤ ∫ s in (0 : ℝ)..|t|, h s := fun f hf => by
    have q : ∀ᵐ s : ℝ, s ∈ Ioc 0 |t| → ‖f s‖ ≤ h s := Eventually.of_forall fun s hs => by
      have e : |s| = s := abs_of_pos hs.1
      have r := hf s (by rw [e]; exact hs.2)
      rw [e] at r
      rw [Real.norm_eq_abs]
      exact r
    have r := intervalIntegral.norm_integral_le_of_norm_le (abs_nonneg t) q
      (ch.intervalIntegrable 0 |t|)
    rw [Real.norm_eq_abs] at r
    exact r
  rcases le_total 0 t with h0 | h0
  · have r := key g b
    have e : |t| = t := abs_of_nonneg h0
    rw [e] at r ⊢
    exact r
  · have r := key (fun s => g (-s)) fun s hs => by
      have r := b (-s) (by rw [abs_neg]; exact hs)
      rw [abs_neg] at r
      exact r
    have e : |t| = -t := abs_of_nonpos h0
    have e2 : ∫ s in (0 : ℝ)..(-t), g (-s) = -∫ s in (0 : ℝ)..t, g s := by
      have k := intervalIntegral.integral_comp_neg (a := 0) (b := -t) g
      rw [neg_neg, neg_zero] at k
      rw [k, intervalIntegral.integral_symm]
    rw [e] at r ⊢
    rw [e2, abs_neg] at r
    exact r

/-- The integral of an exponential function. -/
theorem exp_int {l : ℝ} (hl : 0 < l) (x : ℝ) :
    ∫ s in (0 : ℝ)..x, Real.exp (l * s) = (Real.exp (l * x) - 1) / l := by
  have d : ∀ s ∈ uIcc 0 x, HasDerivAt (fun s : ℝ => Real.exp (l * s) / l) (Real.exp (l * s)) s :=
    fun s _ => by
      have h0 : HasDerivAt (fun s : ℝ => l * s) l s := by
        have h := (hasDerivAt_id' s).const_mul l
        rw [mul_one] at h
        exact h
      exact (h0.exp.div_const l).congr_deriv (mul_div_cancel_right₀ _ hl.ne')
  have c : Continuous fun s : ℝ => Real.exp (l * s) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d (c.intervalIntegrable 0 x)]

  rw [mul_zero, Real.exp_zero, sub_div]

theorem exp_int_le {l : ℝ} (hl : 0 < l) (x : ℝ) :
    ∫ s in (0 : ℝ)..x, Real.exp (l * s) ≤ Real.exp (l * x) / l := by
  rw [exp_int hl]
  exact div_le_div_of_nonneg_right (by linarith) hl.le

/-! ### A series that solves integral equations -/

section Volterra

variable {u0 : ℝ → ℝ → ℝ} {G : ℝ → ℝ → ℝ → ℝ}

/-- The terms of the series. -/
noncomputable def iter (G : ℝ → ℝ → ℝ → ℝ) (u0 : ℝ → ℝ → ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0 => u0
  | n + 1 => fun k t => ∫ s in (0 : ℝ)..t, G k t s * iter G u0 n k s

theorem iter_step (n : ℕ) (k t : ℝ) :
    iter G u0 (n + 1) k t = ∫ s in (0 : ℝ)..t, G k t s * iter G u0 n k s := rfl

theorem iter_cont (hu : Continuous fun z : ℝ × ℝ => u0 z.1 z.2)
    (hG : Continuous fun z : (ℝ × ℝ) × ℝ => G z.1.1 z.1.2 z.2) (n : ℕ) :
    Continuous fun z : ℝ × ℝ => iter G u0 n z.1 z.2 := by
  induction n with
  | zero => exact hu
  | succ n ih =>
    have p : Continuous fun z : (ℝ × ℝ) × ℝ => (z.1.1, z.2) :=
      (continuous_fst.comp continuous_fst).prodMk continuous_snd
    have q : Continuous fun z : (ℝ × ℝ) × ℝ => iter G u0 n z.1.1 z.2 := ih.comp p
    have c : Continuous (Function.uncurry fun (z : ℝ × ℝ) (s : ℝ) =>
        G z.1 z.2 s * iter G u0 n z.1 s) := hG.mul q
    show Continuous fun z : ℝ × ℝ => ∫ s in (0 : ℝ)..z.2, G z.1 z.2 s * iter G u0 n z.1 s
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (a₀ := (0 : ℝ)) (μ := volume) c continuous_snd

/-- On every bounded region the terms fall like (1/2)^n. -/
theorem iter_bound (hu : Continuous fun z : ℝ × ℝ => u0 z.1 z.2)
    (hG : Continuous fun z : (ℝ × ℝ) × ℝ => G z.1.1 z.1.2 z.2) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C W : ℝ, 0 ≤ C ∧ 0 ≤ W ∧ (∀ k t s, |k| ≤ R → |t| ≤ R → |s| ≤ R → |G k t s| ≤ C) ∧
      ∀ n k t, |k| ≤ R → |t| ≤ R → |iter G u0 n k t| ≤ W * (1 / 2) ^ n := by
  have mem : ∀ {x : ℝ}, |x| ≤ R → x ∈ Icc (-R) R := fun h =>
    ⟨(abs_le.1 h).1, (abs_le.1 h).2⟩
  have k2 : IsCompact (Icc (-R) R ×ˢ Icc (-R) R : Set (ℝ × ℝ)) := isCompact_Icc.prod isCompact_Icc
  have k3 : IsCompact ((Icc (-R) R ×ˢ Icc (-R) R) ×ˢ Icc (-R) R : Set ((ℝ × ℝ) × ℝ)) :=
    k2.prod isCompact_Icc
  obtain ⟨A, hA⟩ := k2.exists_bound_of_continuousOn hu.continuousOn
  obtain ⟨C, hC⟩ := k3.exists_bound_of_continuousOn hG.continuousOn
  have a0 : ∀ k t, |k| ≤ R → |t| ≤ R → |u0 k t| ≤ A := fun k t h1 h2 => by
    have h := hA (k, t) ⟨mem h1, mem h2⟩
    rw [Real.norm_eq_abs] at h
    exact h
  have g0 : ∀ k t s, |k| ≤ R → |t| ≤ R → |s| ≤ R → |G k t s| ≤ C := fun k t s h1 h2 h3 => by
    have h := hC ((k, t), s) ⟨⟨mem h1, mem h2⟩, mem h3⟩
    rw [Real.norm_eq_abs] at h
    exact h
  have z : |(0 : ℝ)| ≤ R := by
    rw [abs_zero]
    exact hR
  have A0 : 0 ≤ A := (abs_nonneg _).trans (a0 0 0 z z)
  have C0 : 0 ≤ C := (abs_nonneg _).trans (g0 0 0 0 z z z)
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = 2 * C + 1 := ⟨_, rfl⟩
  have l0 : 0 < l := by linarith
  have Cl : C / l ≤ 1 / 2 := by
    rw [div_le_iff₀ l0]
    linarith
  have step : ∀ n k t, |k| ≤ R → |t| ≤ R →
      |iter G u0 n k t| ≤ A * (1 / 2) ^ n * Real.exp (l * |t|) := by
    intro n
    induction n with
    | zero =>
      intro k t h1 h2
      have e1 : 1 ≤ Real.exp (l * |t|) := Real.one_le_exp (mul_nonneg l0.le (abs_nonneg t))
      have h := mul_le_mul_of_nonneg_left e1 A0
      rw [pow_zero, mul_one]
      rw [mul_one] at h
      exact (a0 k t h1 h2).trans h
    | succ n ih =>
      intro k t h1 h2
      obtain ⟨B, hB⟩ : ∃ B : ℝ, B = C * (A * (1 / 2) ^ n) := ⟨_, rfl⟩
      have P0 : 0 ≤ A * (1 / 2 : ℝ) ^ n := mul_nonneg A0 (pow_nonneg (by norm_num) n)
      have B0 : 0 ≤ B := by
        rw [hB]
        exact mul_nonneg C0 P0
      have ch : Continuous fun s : ℝ => B * Real.exp (l * s) :=
        continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
      have r := int_abs (g := fun s => G k t s * iter G u0 n k s) ch (t := t) fun s hs => by
        have h3 : |s| ≤ R := hs.trans h2
        have r := mul_le_mul (g0 k t s h1 h2 h3) (ih k s h1 h3) (abs_nonneg _) C0

        rw [abs_mul, hB]
        refine r.trans (le_of_eq ?_)
        ring

      rw [intervalIntegral.integral_const_mul] at r
      have r2 := mul_le_mul_of_nonneg_left (exp_int_le l0 |t|) B0
      rw [iter_step]
      refine (r.trans r2).trans ?_
      have e : B * (Real.exp (l * |t|) / l) =
          C / l * (A * (1 / 2) ^ n * Real.exp (l * |t|)) := by
        rw [hB]
        ring
      have r3 := mul_le_mul_of_nonneg_right Cl (mul_nonneg P0 (Real.exp_pos (l * |t|)).le)
      rw [e]
      refine r3.trans (le_of_eq ?_)
      rw [pow_succ]
      ring
  refine ⟨C, A * Real.exp (l * R), C0, mul_nonneg A0 (Real.exp_pos _).le, g0,
    fun n k t h1 h2 => (step n k t h1 h2).trans ?_⟩
  have e1 : Real.exp (l * |t|) ≤ Real.exp (l * R) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h2 l0.le)
  have r := mul_le_mul_of_nonneg_left e1
    (mul_nonneg A0 (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n))
  refine r.trans (le_of_eq ?_)
  ring

/-- **The series solves the integral equation**, for all k at once. -/
theorem volterra (hu : Continuous fun z : ℝ × ℝ => u0 z.1 z.2)
    (hG : Continuous fun z : (ℝ × ℝ) × ℝ => G z.1.1 z.1.2 z.2) :
    ∃ u : ℝ → ℝ → ℝ, (Continuous fun z : ℝ × ℝ => u z.1 z.2) ∧
      ∀ k t, u k t = u0 k t + ∫ s in (0 : ℝ)..t, G k t s * u k s := by
  have sg : ∀ W : ℝ, Summable fun n : ℕ => W * (1 / 2 : ℝ) ^ n := fun W =>
    summable_geometric_two.mul_left W
  refine ⟨fun k t => ∑' n, iter G u0 n k t, ?_, fun k t => ?_⟩
  · refine continuous_iff_continuousAt.2 fun z => ?_
    obtain ⟨k, t⟩ := z
    obtain ⟨R, hR⟩ : ∃ R : ℝ, R = max |k| |t| + 1 := ⟨_, rfl⟩
    have r1 : |k| < R := by
      rw [hR]
      linarith [le_max_left |k| |t|]
    have r2 : |t| < R := by
      rw [hR]
      linarith [le_max_right |k| |t|]
    obtain ⟨C, W, -, -, -, hW⟩ := iter_bound hu hG ((abs_nonneg k).trans r1.le)
    have c : ContinuousOn (fun z : ℝ × ℝ => ∑' n, iter G u0 n z.1 z.2)
        (Icc (-R) R ×ˢ Icc (-R) R) :=
      continuousOn_tsum (fun n => (iter_cont hu hG n).continuousOn) (sg W) fun n z hz => by
        rw [Real.norm_eq_abs]
        exact hW n z.1 z.2 (abs_le.2 ⟨hz.1.1, hz.1.2⟩) (abs_le.2 ⟨hz.2.1, hz.2.2⟩)
    have a1 := abs_lt.1 r1
    have a2 := abs_lt.1 r2
    exact c.continuousAt (prod_mem_nhds (Icc_mem_nhds a1.1 a1.2) (Icc_mem_nhds a2.1 a2.2))
  · obtain ⟨R, hR⟩ : ∃ R : ℝ, R = max |k| |t| := ⟨_, rfl⟩
    have r1 : |k| ≤ R := by
      rw [hR]
      exact le_max_left _ _
    have r2 : |t| ≤ R := by
      rw [hR]
      exact le_max_right _ _
    obtain ⟨C, W, C0, W0, hC, hW⟩ := iter_bound hu hG ((abs_nonneg k).trans r1)
    have inside : ∀ {s : ℝ}, s ∈ uIoc 0 t → |s| ≤ R := fun hs => by
      refine le_trans ?_ r2
      rcases le_total 0 t with h | h
      · rw [uIoc_of_le h] at hs
        rw [abs_of_pos hs.1, abs_of_nonneg h]
        exact hs.2
      · rw [uIoc_of_ge h] at hs
        rw [abs_of_nonpos hs.2, abs_of_nonpos h]
        linarith [hs.1]
    have s0 : ∀ s, |s| ≤ R → Summable fun n => iter G u0 n k s := fun s hs =>
      Summable.of_norm_bounded (sg W) fun n => by
        rw [Real.norm_eq_abs]
        exact hW n k s r1 hs
    have H : HasSum (fun n => ∫ s in (0 : ℝ)..t, G k t s * iter G u0 n k s)
        (∫ s in (0 : ℝ)..t, G k t s * ∑' n, iter G u0 n k s) := by
      refine intervalIntegral.hasSum_integral_of_dominated_convergence
        (fun n _ => C * (W * (1 / 2 : ℝ) ^ n)) ?_ ?_ ?_ ?_ ?_
      · intro n
        have p : Continuous fun s : ℝ => ((k, t), s) := continuous_const.prodMk continuous_id
        have p2 : Continuous fun s : ℝ => (k, s) := continuous_const.prodMk continuous_id
        have c1 : Continuous fun s : ℝ => G k t s := hG.comp p
        have c2 : Continuous fun s : ℝ => iter G u0 n k s := (iter_cont hu hG n).comp p2
        exact (c1.mul c2).aestronglyMeasurable
      · intro n
        refine Eventually.of_forall fun s hs => ?_
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hC k t s r1 r2 (inside hs)) (hW n k s r1 (inside hs)) (abs_nonneg _) C0
      · exact Eventually.of_forall fun s _ => (sg W).mul_left C
      · exact continuous_const.intervalIntegrable _ _
      · exact Eventually.of_forall fun s hs => (s0 s (inside hs)).hasSum.mul_left _
    have e : ∑' n, iter G u0 (n + 1) k t = ∫ s in (0 : ℝ)..t, G k t s * ∑' n, iter G u0 n k s :=
      H.tsum_eq
    show ∑' n, iter G u0 n k t = u0 k t + ∫ s in (0 : ℝ)..t, G k t s * ∑' n, iter G u0 n k s
    have z0 : iter G u0 0 k t = u0 k t := rfl
    rw [(s0 t r2).tsum_eq_zero_add, e, z0]

end Volterra

/-! ### The waves -/

/-- sin(k x)/k, with the value x at k = 0. -/
noncomputable def sig (k x : ℝ) : ℝ := x * Real.sinc (k * x)

theorem sig_eq {k : ℝ} (hk : k ≠ 0) (x : ℝ) : sig k x = Real.sin (k * x) / k := by
  unfold sig
  rcases eq_or_ne x 0 with h | h
  · rw [h, mul_zero, zero_mul, Real.sin_zero, zero_div]
  · rw [Real.sinc_of_ne_zero (mul_ne_zero hk h), mul_div_assoc', mul_comm k x,
      mul_div_mul_left _ _ h]

theorem sig_zero (k : ℝ) : sig k 0 = 0 := by
  unfold sig
  rw [zero_mul]

theorem sig_cont : Continuous fun z : ℝ × ℝ => sig z.1 z.2 :=
  continuous_snd.mul (Real.continuous_sinc.comp (continuous_fst.mul continuous_snd))

theorem sig_abs (k x : ℝ) : |sig k x| ≤ |x| := by
  unfold sig
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg x) (Real.abs_sinc_le_one _)

/-- The solutions u, with the derivative u₁, of all waves k with the start values A and B. -/
structure Mode (V : ℝ → ℝ) (A B : ℝ) (u u₁ : ℝ → ℝ → ℝ) : Prop where
  cont : Continuous fun z : ℝ × ℝ => u z.1 z.2
  cont₁ : Continuous fun z : ℝ × ℝ => u₁ z.1 z.2
  start : ∀ k, u k 0 = A
  start₁ : ∀ k, u₁ k 0 = B
  du : ∀ k t, 0 < k → HasDerivAt (u k) (u₁ k t) t
  du₁ : ∀ k t, 0 < k → HasDerivAt (u₁ k) (-((k ^ 2 + V t) * u k t)) t
  eq : ∀ k t, u k t = A * Real.cos (k * t) + B * sig k t -
    ∫ s in (0 : ℝ)..t, sig k (t - s) * (V s * u k s)

theorem trig_deriv (k t : ℝ) : HasDerivAt (fun t : ℝ => Real.sin (k * t)) (k * Real.cos (k * t)) t ∧
    HasDerivAt (fun t : ℝ => Real.cos (k * t)) (-(k * Real.sin (k * t))) t := by
  have h0 : HasDerivAt (fun t : ℝ => k * t) k t := by
    have h := (hasDerivAt_id' t).const_mul k
    rw [mul_one] at h
    exact h
  exact ⟨h0.sin.congr_deriv (mul_comm _ _), h0.cos.congr_deriv (by ring)⟩

/-- **The waves exist for every continuous V**, continuous in k and t together. -/
theorem mode_exists {V : ℝ → ℝ} (cV : Continuous V) (A B : ℝ) : ∃ u u₁, Mode V A B u u₁ := by
  have c0 : Continuous fun z : ℝ × ℝ => A * Real.cos (z.1 * z.2) + B * sig z.1 z.2 :=
    (continuous_const.mul (Real.continuous_cos.comp (continuous_fst.mul continuous_snd))).add
      (continuous_const.mul sig_cont)
  have cG : Continuous fun z : (ℝ × ℝ) × ℝ => -(sig z.1.1 (z.1.2 - z.2) * V z.2) := by
    have p : Continuous fun z : (ℝ × ℝ) × ℝ => (z.1.1, z.1.2 - z.2) :=
      (continuous_fst.comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_fst).sub continuous_snd)
    exact ((sig_cont.comp p).mul (cV.comp continuous_snd)).neg
  obtain ⟨u, cu, hu⟩ := volterra (u0 := fun k t => A * Real.cos (k * t) + B * sig k t)
    (G := fun k t s => -(sig k (t - s) * V s)) c0 cG
  have eq : ∀ k t, u k t = A * Real.cos (k * t) + B * sig k t -
      ∫ s in (0 : ℝ)..t, sig k (t - s) * (V s * u k s) := fun k t => by
    have e : ∫ s in (0 : ℝ)..t, -(sig k (t - s) * V s) * u k s =
        -∫ s in (0 : ℝ)..t, sig k (t - s) * (V s * u k s) := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun s _ => by

        ring
    have h := hu k t

    rw [e] at h
    rw [h]
    ring
  have cg : ∀ k, Continuous fun s : ℝ => V s * u k s := fun k => by
    have p : Continuous fun s : ℝ => (k, s) := continuous_const.prodMk continuous_id
    exact cV.mul (cu.comp p)
  obtain ⟨u₁, hu₁⟩ : ∃ u₁ : ℝ → ℝ → ℝ, ∀ k t, u₁ k t = -(A * k * Real.sin (k * t)) +
      B * Real.cos (k * t) - ∫ s in (0 : ℝ)..t, Real.cos (k * (t - s)) * (V s * u k s) :=
    ⟨fun k t => -(A * k * Real.sin (k * t)) +
      B * Real.cos (k * t) - ∫ s in (0 : ℝ)..t, Real.cos (k * (t - s)) * (V s * u k s),
      fun _ _ => rfl⟩
  have cs : ∀ k : ℝ, Continuous fun s : ℝ => Real.sin (k * s) := fun k =>
    Real.continuous_sin.comp (continuous_const.mul continuous_id)
  have cc : ∀ k : ℝ, Continuous fun s : ℝ => Real.cos (k * s) := fun k =>
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  -- the two parts of the integrals
  obtain ⟨P, hP⟩ : ∃ P : ℝ → ℝ → ℝ, ∀ k t,
      P k t = ∫ s in (0 : ℝ)..t, Real.cos (k * s) * (V s * u k s) :=
    ⟨fun k t => ∫ s in (0 : ℝ)..t, Real.cos (k * s) * (V s * u k s), fun _ _ => rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ → ℝ → ℝ, ∀ k t,
      Q k t = ∫ s in (0 : ℝ)..t, Real.sin (k * s) * (V s * u k s) :=
    ⟨fun k t => ∫ s in (0 : ℝ)..t, Real.sin (k * s) * (V s * u k s), fun _ _ => rfl⟩
  have dP : ∀ k t, HasDerivAt (P k) (Real.cos (k * t) * (V t * u k t)) t := fun k t => by
    have c : Continuous fun s : ℝ => Real.cos (k * s) * (V s * u k s) := (cc k).mul (cg k)
    have h := intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable 0 t)
      c.aestronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun s => hP k s)
  have dQ : ∀ k t, HasDerivAt (Q k) (Real.sin (k * t) * (V t * u k t)) t := fun k t => by
    have c : Continuous fun s : ℝ => Real.sin (k * s) * (V s * u k s) := (cs k).mul (cg k)
    have h := intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable 0 t)
      c.aestronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun s => hQ k s)
  have iP : ∀ (k t c : ℝ), IntervalIntegrable
      (fun s : ℝ => c * (Real.cos (k * s) * (V s * u k s))) volume 0 t := fun k t c =>
    (continuous_const.mul ((cc k).mul (cg k))).intervalIntegrable 0 t
  have iQ : ∀ (k t c : ℝ), IntervalIntegrable
      (fun s : ℝ => c * (Real.sin (k * s) * (V s * u k s))) volume 0 t := fun k t c =>
    (continuous_const.mul ((cs k).mul (cg k))).intervalIntegrable 0 t
  have split_u : ∀ k t, 0 < k → u k t = A * Real.cos (k * t) + B * (Real.sin (k * t) / k) -
      (Real.sin (k * t) * P k t - Real.cos (k * t) * Q k t) / k := fun k t hk => by
    have e : ∫ s in (0 : ℝ)..t, sig k (t - s) * (V s * u k s) =
        ∫ s in (0 : ℝ)..t, (Real.sin (k * t) / k * (Real.cos (k * s) * (V s * u k s)) -
          Real.cos (k * t) / k * (Real.sin (k * s) * (V s * u k s))) :=
      intervalIntegral.integral_congr fun s _ => by
        have e1 : k * (t - s) = k * t - k * s := by ring
        show sig k (t - s) * (V s * u k s) =
          Real.sin (k * t) / k * (Real.cos (k * s) * (V s * u k s)) -
            Real.cos (k * t) / k * (Real.sin (k * s) * (V s * u k s))
        rw [sig_eq hk.ne', e1, Real.sin_sub]
        ring
    rw [eq k t, e, intervalIntegral.integral_sub (iP k t (Real.sin (k * t) / k))
      (iQ k t (Real.cos (k * t) / k)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ← hP k t, ← hQ k t,
      sig_eq hk.ne']
    ring
  have split_u₁ : ∀ k t, u₁ k t = -(A * k * Real.sin (k * t)) + B * Real.cos (k * t) -
      (Real.cos (k * t) * P k t + Real.sin (k * t) * Q k t) := fun k t => by
    have e : ∫ s in (0 : ℝ)..t, Real.cos (k * (t - s)) * (V s * u k s) =
        ∫ s in (0 : ℝ)..t, (Real.cos (k * t) * (Real.cos (k * s) * (V s * u k s)) +
          Real.sin (k * t) * (Real.sin (k * s) * (V s * u k s))) :=
      intervalIntegral.integral_congr fun s _ => by
        have e1 : k * (t - s) = k * t - k * s := by ring
        show Real.cos (k * (t - s)) * (V s * u k s) = Real.cos (k * t) * (Real.cos (k * s) *
          (V s * u k s)) + Real.sin (k * t) * (Real.sin (k * s) * (V s * u k s))
        rw [e1, Real.cos_sub]
        ring
    rw [hu₁ k t, e, intervalIntegral.integral_add (iP k t (Real.cos (k * t)))
      (iQ k t (Real.sin (k * t))),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ← hP k t, ← hQ k t]
  refine ⟨u, u₁, ⟨cu, ?_, fun k => ?_, fun k => ?_, fun k t hk => ?_, fun k t hk => ?_, eq⟩⟩
  · have p1 : Continuous fun z : (ℝ × ℝ) × ℝ => (z.1.1, z.2) :=
      (continuous_fst.comp continuous_fst).prodMk continuous_snd
    have q1 : Continuous fun z : (ℝ × ℝ) × ℝ => Real.cos (z.1.1 * (z.1.2 - z.2)) :=
      Real.continuous_cos.comp ((continuous_fst.comp continuous_fst).mul
        ((continuous_snd.comp continuous_fst).sub continuous_snd))
    have q2 : Continuous fun z : (ℝ × ℝ) × ℝ => V z.2 * u z.1.1 z.2 :=
      (cV.comp continuous_snd).mul (cu.comp p1)
    have c : Continuous (Function.uncurry fun (z : ℝ × ℝ) (s : ℝ) =>
        Real.cos (z.1 * (z.2 - s)) * (V s * u z.1 s)) := q1.mul q2
    have c2 := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (a₀ := (0 : ℝ)) (μ := volume) c continuous_snd
    have c3 : Continuous fun z : ℝ × ℝ => -(A * z.1 * Real.sin (z.1 * z.2)) +
        B * Real.cos (z.1 * z.2) :=
      ((continuous_const.mul continuous_fst).mul (Real.continuous_sin.comp
        (continuous_fst.mul continuous_snd))).neg.add
        (continuous_const.mul (Real.continuous_cos.comp (continuous_fst.mul continuous_snd)))
    have e : (fun z : ℝ × ℝ => u₁ z.1 z.2) = fun z : ℝ × ℝ => -(A * z.1 * Real.sin (z.1 * z.2)) +
        B * Real.cos (z.1 * z.2) -
          ∫ s in (0 : ℝ)..z.2, Real.cos (z.1 * (z.2 - s)) * (V s * u z.1 s) :=
      funext fun z => hu₁ z.1 z.2
    rw [e]
    exact c3.sub c2
  · rw [eq k 0, mul_zero, Real.cos_zero, sig_zero, intervalIntegral.integral_same]
    ring
  · rw [hu₁ k 0, mul_zero, Real.cos_zero, Real.sin_zero, intervalIntegral.integral_same]
    ring
  · obtain ⟨d1, d2⟩ := trig_deriv k t
    have h := ((d2.const_mul A).fun_add ((d1.div_const k).const_mul B)).fun_sub
      (((d1.fun_mul (dP k t)).fun_sub (d2.fun_mul (dQ k t))).div_const k)
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun s => split_u k s hk)).congr_deriv ?_
    rw [split_u₁]
    have e : k * k⁻¹ = 1 := mul_inv_cancel₀ hk.ne'
    linear_combination (B * Real.cos (k * t) - Real.cos (k * t) * P k t -
      Real.sin (k * t) * Q k t) * e
  · obtain ⟨d1, d2⟩ := trig_deriv k t
    have h := (((d1.const_mul (A * k)).fun_neg).fun_add (d2.const_mul B)).fun_sub
      ((d2.fun_mul (dP k t)).fun_add (d1.fun_mul (dQ k t)))
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun s => split_u₁ k s)).congr_deriv ?_
    have e : k * k⁻¹ = 1 := mul_inv_cancel₀ hk.ne'
    have t1 : Real.sin (k * t) ^ 2 + Real.cos (k * t) ^ 2 = 1 := Real.sin_sq_add_cos_sq _
    have r := split_u k t hk
    have r2 : k ^ 2 * u k t = A * k ^ 2 * Real.cos (k * t) + B * k * Real.sin (k * t) -
        k * (Real.sin (k * t) * P k t - Real.cos (k * t) * Q k t) := by
      linear_combination k ^ 2 * r + (B * k * Real.sin (k * t) -
        k * (Real.sin (k * t) * P k t - Real.cos (k * t) * Q k t)) * e
    linear_combination (-(V t * u k t)) * t1 + r2

/-! ### The size of the waves -/

/-- Growth: |F'| ≤ C F + D gives F ≤ (F(0) + D |t|) exp(C |t|), for both signs of t. -/
theorem growth {F F₁ : ℝ → ℝ} {C D L : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (d : ∀ t, HasDerivAt F (F₁ t) t) (b : ∀ t, |t| ≤ L → |F₁ t| ≤ C * F t + D) {t : ℝ}
    (ht : |t| ≤ L) : F t ≤ (F 0 + D * |t|) * Real.exp (C * |t|) := by
  have key : ∀ H H₁ : ℝ → ℝ, (∀ t, HasDerivAt H (H₁ t) t) →
      (∀ t, |t| ≤ L → H₁ t ≤ C * H t + D) → ∀ t, 0 ≤ t → t ≤ L →
      H t ≤ (H 0 + D * t) * Real.exp (C * t) := by
    intro H H₁ dH bH t t0 tL
    have dE : ∀ s : ℝ, HasDerivAt (fun s : ℝ => Real.exp (-(C * s))) (Real.exp (-(C * s)) * -C) s :=
      fun s => by
        have h0 : HasDerivAt (fun s : ℝ => -(C * s)) (-C) s := by
          have h := ((hasDerivAt_id' s).const_mul C).fun_neg
          rw [mul_one] at h
          exact h
        exact h0.exp
    have dJ : ∀ s : ℝ, HasDerivAt (fun s : ℝ => D * s - H s * Real.exp (-(C * s)))
        (D * 1 - (H₁ s * Real.exp (-(C * s)) + H s * (Real.exp (-(C * s)) * -C))) s := fun s =>
      ((hasDerivAt_id' s).const_mul D).fun_sub ((dH s).fun_mul (dE s))
    have mono := monotoneOn_of_deriv_nonneg (convex_Icc 0 L)
      (f := fun s : ℝ => D * s - H s * Real.exp (-(C * s)))
      (fun s _ => (dJ s).continuousAt.continuousWithinAt)
      (fun s _ => (dJ s).differentiableAt.differentiableWithinAt) fun s hs => by
        have hs' := interior_subset hs
        have s1 : |s| ≤ L := by
          rw [abs_of_nonneg hs'.1]
          exact hs'.2
        have e0 := Real.exp_pos (-(C * s))
        have e1 : Real.exp (-(C * s)) ≤ 1 :=
          Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hC hs'.1))
        have r1 := mul_le_mul_of_nonneg_right (bH s s1) e0.le
        have r2 := mul_le_mul_of_nonneg_left e1 hD
        rw [(dJ s).deriv]
        have e : (C * H s + D) * Real.exp (-(C * s)) =
            D * Real.exp (-(C * s)) - H s * (Real.exp (-(C * s)) * -C) := by ring
        rw [e] at r1
        linarith
    have h := mono ⟨le_refl 0, t0.trans tL⟩ ⟨t0, tL⟩ t0

    beta_reduce at h
    rw [mul_zero, mul_zero, neg_zero, Real.exp_zero, mul_one, zero_sub] at h
    have p : Real.exp (-(C * t)) * Real.exp (C * t) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h2 : H t * Real.exp (-(C * t)) ≤ H 0 + D * t := by linarith
    have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (C * t)).le
    rw [mul_assoc, p, mul_one] at h3
    exact h3
  rcases le_total 0 t with h0 | h0
  · rw [abs_of_nonneg h0] at ht ⊢
    exact key F F₁ d (fun t ht => (le_abs_self _).trans (b t ht)) t h0 ht
  · rw [abs_of_nonpos h0] at ht ⊢
    have k := key (fun s => F (-s)) (fun s => -F₁ (-s)) (fun s => by
        have h : HasDerivAt (fun s => F (-s)) (F₁ (-s) * -1) s := (d (-s)).comp s (hasDerivAt_neg s)
        exact h.congr_deriv (by ring))
      (fun s hs => by
        have r := b (-s) (by rw [abs_neg]; exact hs)
        exact (neg_le_abs _).trans r) (-t) (neg_nonneg.2 h0) ht

    rw [neg_neg, neg_zero] at k
    exact k

/-- For k ≥ κ the wave and its derivative over k stay below one constant. -/
theorem mode_high {V : ℝ → ℝ} {A B : ℝ} {u u₁ : ℝ → ℝ → ℝ} (M : Mode V A B u u₁) {W L κ : ℝ}
    (hW : 0 ≤ W) (hκ : 0 < κ) (hV : ∀ t, |t| ≤ L → |V t| ≤ W) {k t : ℝ} (hk : κ ≤ k)
    (ht : |t| ≤ L) :
    k ^ 2 * u k t ^ 2 + u₁ k t ^ 2 ≤ (k ^ 2 * A ^ 2 + B ^ 2) * Real.exp (W / κ * L) := by
  have k0 : 0 < k := hκ.trans_le hk
  have d : ∀ t, HasDerivAt (fun t => k ^ 2 * u k t ^ 2 + u₁ k t ^ 2)
      (-(2 * (V t * (u k t * u₁ k t)))) t := fun t => by
    have h := (((M.du k t k0).fun_mul (M.du k t k0)).const_mul (k ^ 2)).fun_add
      ((M.du₁ k t k0).fun_mul (M.du₁ k t k0))
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)).congr_deriv (by ring)
    show k ^ 2 * u k s ^ 2 + u₁ k s ^ 2 = k ^ 2 * (u k s * u k s) + u₁ k s * u₁ k s
    ring
  have b : ∀ t, |t| ≤ L → |-(2 * (V t * (u k t * u₁ k t)))| ≤
      W / κ * (k ^ 2 * u k t ^ 2 + u₁ k t ^ 2) + 0 := fun t ht => by
    have r1 : 2 * |u k t * u₁ k t| ≤ κ⁻¹ * (k ^ 2 * u k t ^ 2 + u₁ k t ^ 2) := by
      have q0 : 0 < κ⁻¹ := inv_pos.2 hκ
      have s1 : 2 * (k * |u k t| * |u₁ k t|) ≤ k ^ 2 * u k t ^ 2 + u₁ k t ^ 2 := by
        have h := sq_nonneg (k * |u k t| - |u₁ k t|)
        have e1 := sq_abs (u k t)
        have e2 := sq_abs (u₁ k t)
        have e : (k * |u k t| - |u₁ k t|) ^ 2 =
            k ^ 2 * |u k t| ^ 2 + |u₁ k t| ^ 2 - 2 * (k * |u k t| * |u₁ k t|) := by ring
        rw [e, e1, e2] at h
        linarith
      have s2 := mul_le_mul_of_nonneg_left s1 q0.le
      have s3 : 1 ≤ κ⁻¹ * k := by
        rw [inv_mul_eq_div, one_le_div hκ]
        exact hk
      have s4 := mul_le_mul_of_nonneg_right s3
        (mul_nonneg zero_le_two (mul_nonneg (abs_nonneg (u k t)) (abs_nonneg (u₁ k t))))
      rw [abs_mul]
      refine le_trans (le_of_eq ?_) (s4.trans ((le_of_eq ?_).trans s2)) <;> ring
    have r2 := mul_le_mul (hV t ht) r1 (mul_nonneg zero_le_two (abs_nonneg _)) hW
    rw [abs_neg, abs_mul, abs_mul, abs_two, add_zero]
    refine le_trans (le_of_eq ?_) (r2.trans (le_of_eq ?_))
    · ring
    · rw [div_eq_mul_inv]
      ring
  have g := growth (div_nonneg hW hκ.le) (le_refl 0) d b ht

  rw [M.start k, M.start₁ k, zero_mul, add_zero] at g
  refine g.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
    (mul_le_mul_of_nonneg_left ht (div_nonneg hW hκ.le))) ?_)
  exact add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)

theorem abs_of_sq {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : |x| ≤ y :=
  abs_le_of_sq_le_sq h hy

/-- The same for the wave that starts with 1 and 0: one constant for all k ≥ κ. -/
theorem even_high {V : ℝ → ℝ} {u u₁ : ℝ → ℝ → ℝ} (M : Mode V 1 0 u u₁) {W L κ : ℝ}
    (hW : 0 ≤ W) (hκ : 0 < κ) (hV : ∀ t, |t| ≤ L → |V t| ≤ W) {k t : ℝ} (hk : κ ≤ k)
    (ht : |t| ≤ L) :
    |u k t| ≤ Real.exp (W / κ * L) ∧ |u₁ k t| ≤ k * Real.exp (W / κ * L) := by
  have k0 : 0 < k := hκ.trans_le hk
  have h := mode_high M hW hκ hV hk ht
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (W / κ * L) := ⟨_, rfl⟩
  have L0 : 0 ≤ L := (abs_nonneg t).trans ht
  have E1 : 1 ≤ E := by
    rw [hE]
    exact Real.one_le_exp (mul_nonneg (div_nonneg hW hκ.le) L0)
  have e : k ^ 2 * (1 : ℝ) ^ 2 + 0 ^ 2 = k ^ 2 := by ring
  rw [e, ← hE] at h
  rw [← hE]
  have E2 : E ≤ E ^ 2 := by
    have r := mul_le_mul_of_nonneg_left E1 (zero_le_one.trans E1)
    rw [mul_one] at r
    rw [pow_two]
    exact r
  have k2 : 0 < k ^ 2 := pow_pos k0 2
  have b := mul_le_mul_of_nonneg_left E2 k2.le
  constructor
  · refine abs_of_sq (zero_le_one.trans E1) ?_
    refine le_of_mul_le_mul_left ?_ k2
    linarith [sq_nonneg (u₁ k t)]
  · refine abs_of_sq (mul_nonneg k0.le (zero_le_one.trans E1)) ?_
    rw [mul_pow]
    linarith [mul_nonneg k2.le (sq_nonneg (u k t))]

/-- The determinant of the two basic solutions is one. -/
theorem wronskian {V : ℝ → ℝ} {c c₁ s s₁ : ℝ → ℝ → ℝ} (C : Mode V 1 0 c c₁)
    (S : Mode V 0 1 s s₁)
    {k : ℝ} (hk : 0 < k) (t : ℝ) : c k t * s₁ k t - c₁ k t * s k t = 1 := by
  have d : ∀ t, HasDerivAt (fun t => c k t * s₁ k t - c₁ k t * s k t) 0 t := fun t =>
    (((C.du k t hk).fun_mul (S.du₁ k t hk)).fun_sub
      ((C.du₁ k t hk).fun_mul (S.du k t hk))).congr_deriv (by ring)
  have h := is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt) (fun s => (d s).deriv) t 0

  rw [h, C.start, C.start₁, S.start, S.start₁]
  norm_num

end QBIR78N1090ModeFlow
#print axioms QBIR78N1090ModeFlow.int_abs
#print axioms QBIR78N1090ModeFlow.exp_int
#print axioms QBIR78N1090ModeFlow.exp_int_le
#print axioms QBIR78N1090ModeFlow.iter_step
#print axioms QBIR78N1090ModeFlow.iter_cont
#print axioms QBIR78N1090ModeFlow.iter_bound
#print axioms QBIR78N1090ModeFlow.volterra
#print axioms QBIR78N1090ModeFlow.sig_eq
#print axioms QBIR78N1090ModeFlow.sig_zero
#print axioms QBIR78N1090ModeFlow.sig_cont
#print axioms QBIR78N1090ModeFlow.sig_abs
#print axioms QBIR78N1090ModeFlow.trig_deriv
#print axioms QBIR78N1090ModeFlow.mode_exists
#print axioms QBIR78N1090ModeFlow.growth
#print axioms QBIR78N1090ModeFlow.mode_high
#print axioms QBIR78N1090ModeFlow.abs_of_sq
#print axioms QBIR78N1090ModeFlow.even_high
#print axioms QBIR78N1090ModeFlow.wronskian

namespace QBIR78N1708RadialIntegral
open Set Filter MeasureTheory intervalIntegral Real
open scoped Topology
set_option maxHeartbeats 4000000

/-- A box side that contains the support is a whole line. -/
theorem line_whole {f : ℝ → ℝ} {α β R : ℝ} (R0 : 0 ≤ R) (hf : ∀ z, R ≤ |z| → f z = 0)
    (hα : α ≤ -R) (hβ : R ≤ β) : ∫ z in α..β, f z = ∫ z, f z := by
  have hab : α ≤ β := by linarith
  rw [intervalIntegral.integral_of_le hab]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => hf z ?_)
  by_cases h1 : z ≤ α
  · have : z ≤ -R := h1.trans hα
    have := neg_le_abs z
    linarith
  · have h1 := not_le.1 h1
    have h2 : β < z := by
      by_contra h3
      have h3 := not_lt.1 h3
      exact hz ⟨h1, h3⟩
    have := le_abs_self z
    linarith

/-- Outside the ball the radius is large. -/
theorem big_y {x y z R : ℝ} (R0 : 0 ≤ R) (hy : R ≤ |y|) : R ≤ √(x * x + y * y + z * z) := by
  have h1 : R * R ≤ y * y := by
    have := mul_le_mul hy hy R0 (abs_nonneg y)
    rwa [abs_mul_abs_self] at this
  calc R = √(R * R) := (Real.sqrt_mul_self R0).symm
    _ ≤ √(x * x + y * y + z * z) :=
        Real.sqrt_le_sqrt (by nlinarith [mul_self_nonneg x, mul_self_nonneg z])

theorem big_z {x y z R : ℝ} (R0 : 0 ≤ R) (hz : R ≤ |z|) : R ≤ √(x * x + y * y + z * z) := by
  have e : x * x + y * y + z * z = x * x + z * z + y * y := by ring
  rw [e]
  exact big_y R0 hz

theorem big_x {x y z R : ℝ} (R0 : 0 ≤ R) (hx : R ≤ |x|) : R ≤ √(x * x + y * y + z * z) := by
  have e : x * x + y * y + z * z = y * y + x * x + z * z := by ring
  rw [e]
  exact big_y R0 hx

section Radial

variable {G : ℝ → ℝ} {R : ℝ}

/-- A(s) = ∫_s^R u G(u) du. -/
noncomputable def A (G : ℝ → ℝ) (R s : ℝ) : ℝ := -∫ u in R..s, u * G u

theorem A_deriv (cG : Continuous G) (s : ℝ) : HasDerivAt (A G R) (-(s * G s)) s := by
  have c : Continuous fun u => u * G u := continuous_id.fun_mul cG
  exact ((c.integral_hasStrictDerivAt R s).hasDerivAt).fun_neg

theorem A_cont (cG : Continuous G) : Continuous (A G R) :=
  continuous_iff_continuousAt.2 fun s => (A_deriv cG s).continuousAt

theorem A_zero (hz : ∀ s, R ≤ s → G s = 0) {s : ℝ} (hs : R ≤ s) : A G R s = 0 := by
  unfold A
  have e : ∫ u in R..s, u * G u = ∫ u in R..s, (0 : ℝ) := by
    refine intervalIntegral.integral_congr (fun u hu => ?_)
    rw [uIcc_of_le hs] at hu
    simp only [hz u hu.1, mul_zero]
  rw [e, intervalIntegral.integral_zero, neg_zero]

/-- **One plane, after polar coordinates**: ∫₀^R r G(√(x² + r²)) dr = A(|x|). -/
theorem slice_eq (cG : Continuous G) (hz : ∀ s, R ≤ s → G s = 0) (R0 : 0 < R) (x : ℝ) :
    ∫ r in (0 : ℝ)..R, r * G (√(x * x + r * r)) = A G R |x| := by
  have cS : Continuous fun r : ℝ => √(x * x + r * r) := by fun_prop
  have cf : Continuous fun r : ℝ => A G R (√(x * x + r * r)) := (A_cont cG).comp cS
  have cd : Continuous fun r : ℝ => -(r * G (√(x * x + r * r))) := by
    have := cG.comp cS
    exact (continuous_id.fun_mul this).fun_neg
  have hd : ∀ r ∈ Ioo (0 : ℝ) R, HasDerivAt (fun r => A G R (√(x * x + r * r)))
      (-(r * G (√(x * x + r * r)))) r := by
    intro r hr
    have p : 0 < x * x + r * r := by nlinarith [mul_self_nonneg x, hr.1]
    have h1 : HasDerivAt (fun r => x * x + r * r) (1 * r + r * 1) r :=
      ((hasDerivAt_id' r).fun_mul (hasDerivAt_id' r)).const_add (x * x)
    have h2 : HasDerivAt (fun r => √(x * x + r * r))
        (1 / (2 * √(x * x + r * r)) * (1 * r + r * 1)) r :=
      HasDerivAt.comp (h₂ := fun y : ℝ => √y) (h := fun r => x * x + r * r) r
        (Real.hasDerivAt_sqrt p.ne') h1
    have h3 : HasDerivAt (fun r => A G R (√(x * x + r * r)))
        (-(√(x * x + r * r) * G (√(x * x + r * r))) *
          (1 / (2 * √(x * x + r * r)) * (1 * r + r * 1))) r :=
      HasDerivAt.comp (h₂ := A G R) (h := fun r => √(x * x + r * r)) r
        (A_deriv (R := R) cG (√(x * x + r * r))) h2
    refine h3.congr_deriv ?_
    have sp : 0 < √(x * x + r * r) := Real.sqrt_pos.2 p
    generalize √(x * x + r * r) = S at sp ⊢
    field_simp
    ring

  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le R0.le cf.continuousOn hd
    (cd.intervalIntegrable 0 R)

  rw [intervalIntegral.integral_neg] at key
  have eR : A G R (√(x * x + R * R)) = 0 := by
    refine A_zero hz ?_
    calc R = √(R * R) := (Real.sqrt_mul_self R0.le).symm
      _ ≤ √(x * x + R * R) := Real.sqrt_le_sqrt (by nlinarith [mul_self_nonneg x])
  have e0 : A G R (√(x * x + 0 * 0)) = A G R |x| := by
    rw [mul_zero, add_zero, Real.sqrt_mul_self_eq_abs]
  rw [eR, e0] at key
  linarith

/-- ∫ over (π, π) of 1. -/
theorem theta_int : ∫ _θ in Ioo (-π) π, (1 : ℝ) = 2 * π := by
  have hp : -π ≤ π := by linarith [Real.pi_pos]
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hp,
    intervalIntegral.integral_const, smul_eq_mul, mul_one]
  ring

/-- The radial half-line is the interval (0, R]. -/
theorem half_line (cG : Continuous G) (hz : ∀ s, R ≤ s → G s = 0) (R0 : 0 < R) (x : ℝ) :
    ∫ r in Ioi (0 : ℝ), r * G (√(x * x + r * r)) = ∫ r in (0 : ℝ)..R, r * G (√(x * x + r * r)) := by
  have cf : Continuous fun r : ℝ => r * G (√(x * x + r * r)) := by
    have cS : Continuous fun r : ℝ => √(x * x + r * r) := by fun_prop
    exact continuous_id.fun_mul (cG.comp cS)
  have zR : ∀ r ∈ Ioi R, r * G (√(x * x + r * r)) = 0 := by
    intro r hr
    have hr' : R < r := hr
    have : R ≤ √(x * x + r * r) :=
      calc R ≤ r := hr'.le
        _ = √(r * r) := (Real.sqrt_mul_self (R0.le.trans hr'.le)).symm
        _ ≤ √(x * x + r * r) := Real.sqrt_le_sqrt (by nlinarith [mul_self_nonneg x])
    rw [hz _ this, mul_zero]
  have iR : IntegrableOn (fun r : ℝ => r * G (√(x * x + r * r))) (Ioi R) :=
    (integrableOn_zero).congr_fun (fun r hr => (zR r hr).symm) measurableSet_Ioi
  rw [intervalIntegral.integral_of_le R0.le, ← Ioc_union_Ioi_eq_Ioi R0.le,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi (cf.integrableOn_Ioc) iR,
    setIntegral_eq_zero_of_forall_eq_zero zR, add_zero]

/-- **One plane**: ∫∫ G(√(x² + y² + z²)) dy dz = 2π·A(|x|). -/
theorem plane_polar (cG : Continuous G) (hz : ∀ s, R ≤ s → G s = 0) (R0 : 0 < R) (x : ℝ) :
    ∫ p : ℝ × ℝ, G (√(x * x + p.1 * p.1 + p.2 * p.2)) = 2 * π * A G R |x| := by
  rw [← integral_comp_polarCoord_symm]
  refine (MeasureTheory.integral_congr_ae (g := fun p : ℝ × ℝ =>
    (fun r : ℝ => r * G (√(x * x + r * r))) p.1 * (fun _ : ℝ => (1 : ℝ)) p.2) ?_).trans ?_
  · refine Filter.Eventually.of_forall (fun p => ?_)
    have hA : (p.1 * Real.cos p.2) * (p.1 * Real.cos p.2) +
        (p.1 * Real.sin p.2) * (p.1 * Real.sin p.2) = p.1 * p.1 := by
      linear_combination (p.1 * p.1) * Real.sin_sq_add_cos_sq p.2
    show p.1 • G (√(x * x + (p.1 * Real.cos p.2) * (p.1 * Real.cos p.2) +
        (p.1 * Real.sin p.2) * (p.1 * Real.sin p.2))) = p.1 * G (√(x * x + p.1 * p.1)) * 1
    rw [add_assoc, hA, smul_eq_mul, mul_one]
  · rw [polarCoord_target, Measure.volume_eq_prod,
      setIntegral_prod_mul (fun r : ℝ => r * G (√(x * x + r * r))) (fun _ : ℝ => (1 : ℝ))]

    rw [theta_int, half_line cG hz R0 x, slice_eq cG hz R0 x]
    ring

/-- The plane integral is a box integral. -/
theorem plane_box (cG : Continuous G) (hz : ∀ s, R ≤ s → G s = 0) (R0 : 0 < R) (x : ℝ)
    {α2 β2 α3 β3 : ℝ} (h2 : α2 ≤ -R) (h2' : R ≤ β2) (h3 : α3 ≤ -R) (h3' : R ≤ β3) :
    ∫ y in α2..β2, ∫ z in α3..β3, G (√(x * x + y * y + z * z)) =
      ∫ p : ℝ × ℝ, G (√(x * x + p.1 * p.1 + p.2 * p.2)) := by
  have inner : ∀ y, ∫ z in α3..β3, G (√(x * x + y * y + z * z)) =
      ∫ z, G (√(x * x + y * y + z * z)) := fun y =>
    line_whole R0.le (fun z hz' => hz _ (big_z R0.le hz')) h3 h3'
  have e1 : ∫ y in α2..β2, ∫ z in α3..β3, G (√(x * x + y * y + z * z)) =
      ∫ y in α2..β2, ∫ z, G (√(x * x + y * y + z * z)) :=
    intervalIntegral.integral_congr (fun y _ => inner y)
  have e2 : ∫ y in α2..β2, ∫ z, G (√(x * x + y * y + z * z)) =
      ∫ y, ∫ z, G (√(x * x + y * y + z * z)) := by
    refine line_whole R0.le (fun y hy => ?_) h2 h2'
    have : ∀ z, G (√(x * x + y * y + z * z)) = 0 := fun z => hz _ (big_y R0.le hy)
    simp only [this, MeasureTheory.integral_zero]
  have cF : Continuous fun p : ℝ × ℝ => G (√(x * x + p.1 * p.1 + p.2 * p.2)) := by
    have cS : Continuous fun p : ℝ × ℝ => √(x * x + p.1 * p.1 + p.2 * p.2) := by fun_prop
    exact cG.comp cS
  have sF : HasCompactSupport fun p : ℝ × ℝ => G (√(x * x + p.1 * p.1 + p.2 * p.2)) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ × ℝ) R) (fun p hp => ?_)
    rw [Metric.mem_closedBall, dist_zero_right, not_le, Prod.norm_def] at hp
    rcases lt_max_iff.1 hp with h | h
    · rw [Real.norm_eq_abs] at h
      exact hz _ (big_y R0.le h.le)
    · rw [Real.norm_eq_abs] at h
      exact hz _ (big_z R0.le h.le)
  have iF : Integrable (fun p : ℝ × ℝ => G (√(x * x + p.1 * p.1 + p.2 * p.2))) volume :=
    cF.integrable_of_hasCompactSupport sF
  rw [e1, e2, Measure.volume_eq_prod]
  rw [Measure.volume_eq_prod] at iF
  rw [integral_prod _ iF]

/-- **The cube integral of a radial function.** -/
theorem radial_box (cG : Continuous G) (hz : ∀ s, R ≤ s → G s = 0) (R0 : 0 < R)
    {α1 β1 α2 β2 α3 β3 : ℝ} (h1 : α1 ≤ -R) (h1' : R ≤ β1) (h2 : α2 ≤ -R) (h2' : R ≤ β2)
    (h3 : α3 ≤ -R) (h3' : R ≤ β3) :
    ∫ x in α1..β1, ∫ y in α2..β2, ∫ z in α3..β3, G (√(x * x + y * y + z * z)) =
      4 * π * ∫ s in (0 : ℝ)..R, s * (s * G s) := by
  have cA : Continuous fun x : ℝ => A G R |x| := (A_cont cG).comp continuous_abs
  have e1 : ∫ x in α1..β1, ∫ y in α2..β2, ∫ z in α3..β3, G (√(x * x + y * y + z * z)) =
      ∫ x in α1..β1, 2 * π * A G R |x| :=
    intervalIntegral.integral_congr (fun x _ => by

      rw [plane_box cG hz R0 x h2 h2' h3 h3', plane_polar cG hz R0 x])
  have zA : ∀ x : ℝ, R ≤ |x| → 2 * π * A G R |x| = 0 := fun x hx => by
    rw [A_zero hz hx, mul_zero]
  have e2 : ∫ x in α1..β1, 2 * π * A G R |x| = ∫ x in (-R)..R, 2 * π * A G R |x| := by
    rw [line_whole R0.le zA h1 h1', line_whole R0.le zA le_rfl le_rfl]
  -- the even integral
  have e3 : ∫ x in (-R)..0, A G R |x| = ∫ x in (0 : ℝ)..R, A G R x := by
    have q := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := R) (fun x => A G R |x|)
    simp only [abs_neg, neg_zero] at q
    rw [← q]
    refine intervalIntegral.integral_congr (fun x hx => ?_)
    rw [uIcc_of_le R0.le] at hx
    simp only [abs_of_nonneg hx.1]
  have e4 : ∫ x in (-R)..R, A G R |x| = 2 * ∫ x in (0 : ℝ)..R, A G R x := by
    have i1 : IntervalIntegrable (fun x : ℝ => A G R |x|) volume (-R) 0 :=
      cA.intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun x : ℝ => A G R |x|) volume 0 R :=
      cA.intervalIntegrable _ _
    rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2, e3]
    have e5 : ∫ x in (0 : ℝ)..R, A G R |x| = ∫ x in (0 : ℝ)..R, A G R x := by
      refine intervalIntegral.integral_congr (fun x hx => ?_)
      rw [uIcc_of_le R0.le] at hx
      simp only [abs_of_nonneg hx.1]
    rw [e5]
    ring
  -- integration by parts
  have e6 : ∫ x in (0 : ℝ)..R, A G R x = ∫ x in (0 : ℝ)..R, x * (x * G x) := by
    have cB : Continuous fun x : ℝ => x * (x * G x) := continuous_id.fun_mul (continuous_id.fun_mul cG)
    have hd : ∀ x ∈ uIcc (0 : ℝ) R, HasDerivAt (fun x => x * A G R x)
        (A G R x - x * (x * G x)) x := by
      intro x _
      have h := (hasDerivAt_id' x).fun_mul (A_deriv (R := R) cG x)
      refine h.congr_deriv ?_
      ring
    have cA2 : Continuous (fun x : ℝ => A G R x) := A_cont cG
    have cD : Continuous (fun x : ℝ => A G R x - x * (x * G x)) := cA2.fun_sub cB
    have j1 : IntervalIntegrable (fun x : ℝ => A G R x) volume 0 R := cA2.intervalIntegrable _ _
    have j2 : IntervalIntegrable (fun x : ℝ => x * (x * G x)) volume 0 R :=
      cB.intervalIntegrable _ _
    have key := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (cD.intervalIntegrable 0 R)
    rw [intervalIntegral.integral_sub j1 j2, A_zero hz (le_refl R)] at key
    linarith
  rw [e1, e2, intervalIntegral.integral_const_mul, e4, e6]
  ring

end Radial

end QBIR78N1708RadialIntegral
#print axioms QBIR78N1708RadialIntegral.line_whole
#print axioms QBIR78N1708RadialIntegral.big_y
#print axioms QBIR78N1708RadialIntegral.big_z
#print axioms QBIR78N1708RadialIntegral.big_x
#print axioms QBIR78N1708RadialIntegral.A_deriv
#print axioms QBIR78N1708RadialIntegral.A_cont
#print axioms QBIR78N1708RadialIntegral.A_zero
#print axioms QBIR78N1708RadialIntegral.slice_eq
#print axioms QBIR78N1708RadialIntegral.theta_int
#print axioms QBIR78N1708RadialIntegral.half_line
#print axioms QBIR78N1708RadialIntegral.plane_polar
#print axioms QBIR78N1708RadialIntegral.plane_box
#print axioms QBIR78N1708RadialIntegral.radial_box

namespace QBIR78N921Jets
open Set Filter Asymptotics
open scoped Topology
set_option maxHeartbeats 1000000

section Basics

/-- f(ε) = c₀ + c₁ ε + c₂ ε² + o(ε²) at ε = 0. -/
def Jet (f : ℝ → ℝ) (c0 c1 c2 : ℝ) : Prop :=
  (fun e : ℝ => f e - (c0 + c1 * e + c2 * e ^ 2)) =o[𝓝 (0 : ℝ)] fun e : ℝ => e ^ 2

variable {f g : ℝ → ℝ} {c0 c1 c2 d0 d1 d2 : ℝ}

/-- Expansions with equal coefficients. -/
theorem Jet.coeff (h : Jet f c0 c1 c2) (h0 : c0 = d0) (h1 : c1 = d1) (h2 : c2 = d2) :
    Jet f d0 d1 d2 := by
  subst h0 h1 h2
  exact h

/-- A quadratic polynomial is its own expansion. -/
theorem jet_poly (c0 c1 c2 : ℝ) : Jet (fun e : ℝ => c0 + c1 * e + c2 * e ^ 2) c0 c1 c2 := by
  unfold Jet
  have e1 : (fun e : ℝ => c0 + c1 * e + c2 * e ^ 2 - (c0 + c1 * e + c2 * e ^ 2)) =
      fun _ : ℝ => (0 : ℝ) := funext fun e => sub_self _
  rw [e1]
  exact isLittleO_zero _ _

/-- A function that equals a quadratic polynomial. -/
theorem jet_of_eq (h : ∀ e, f e = c0 + c1 * e + c2 * e ^ 2) : Jet f c0 c1 c2 := by
  have e1 : f = fun e : ℝ => c0 + c1 * e + c2 * e ^ 2 := funext h
  rw [e1]
  exact jet_poly c0 c1 c2

theorem Jet.add (hf : Jet f c0 c1 c2) (hg : Jet g d0 d1 d2) :
    Jet (fun e => f e + g e) (c0 + d0) (c1 + d1) (c2 + d2) := by
  unfold Jet at hf hg ⊢
  have e1 : (fun e : ℝ => f e + g e - (c0 + d0 + (c1 + d1) * e + (c2 + d2) * e ^ 2)) =
      fun e : ℝ => (f e - (c0 + c1 * e + c2 * e ^ 2)) + (g e - (d0 + d1 * e + d2 * e ^ 2)) := by
    funext e
    ring
  rw [e1]
  exact IsLittleO.add hf hg

/-- The remainder of an expansion is bounded by any multiple of ε². -/
theorem Jet.small (hf : Jet f c0 c1 c2) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ e : ℝ in 𝓝 0, |f e - (c0 + c1 * e + c2 * e ^ 2)| ≤ c * e ^ 2 := by
  unfold Jet at hf
  filter_upwards [(isLittleO_iff.1 hf) hc] with e he
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg e)] at he
  exact he

/-- To show an expansion one bounds the remainder. -/
theorem jet_of_small
    (h : ∀ c : ℝ, 0 < c → ∀ᶠ e : ℝ in 𝓝 0, |f e - (c0 + c1 * e + c2 * e ^ 2)| ≤ c * e ^ 2) :
    Jet f c0 c1 c2 := by
  unfold Jet
  rw [isLittleO_iff]
  intro c hc
  filter_upwards [h c hc] with e he
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg e)]
  exact he

theorem near_small {c : ℝ} (hc : 0 < c) : ∀ᶠ e : ℝ in 𝓝 0, |e| ≤ c := by
  refine Metric.eventually_nhds_iff.2 ⟨c, hc, ?_⟩
  intro e he
  rw [Real.dist_eq, sub_zero] at he
  exact he.le

theorem near_one : ∀ᶠ e : ℝ in 𝓝 0, |e| ≤ 1 := near_small one_pos

/-- A quadratic polynomial is bounded on [−1, 1]. -/
theorem poly_bound {e : ℝ} (he : |e| ≤ 1) : |c0 + c1 * e + c2 * e ^ 2| ≤ |c0| + |c1| + |c2| := by
  have h1 : |c1 * e| ≤ |c1| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg c1) he
  have h2 : |c2 * e ^ 2| ≤ |c2| := by
    rw [abs_mul, abs_pow]
    exact mul_le_of_le_one_right (abs_nonneg c2) (pow_le_one₀ (abs_nonneg e) he)
  have h3 := abs_add_le (c0 + c1 * e) (c2 * e ^ 2)
  have h4 := abs_add_le c0 (c1 * e)
  linarith

/-- The product of two expansions. -/
theorem Jet.mul (hf : Jet f c0 c1 c2) (hg : Jet g d0 d1 d2) :
    Jet (fun e => f e * g e) (c0 * d0) (c0 * d1 + c1 * d0) (c0 * d2 + c1 * d1 + c2 * d0) := by
  refine jet_of_small ?_
  intro c hc
  obtain ⟨A, hA⟩ : ∃ A, A = |c0| + |c1| + |c2| := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = |d0| + |d1| + |d2| := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by
    rw [hA]
    positivity
  have hB0 : 0 ≤ B := by
    rw [hB]
    positivity
  have hs : 0 < c / (3 * (A + B + 2)) := by positivity
  have h1s : 0 < min 1 (c / (3 * (A + B + 2))) := lt_min one_pos hs
  have ht : 0 < c / (3 * (2 * A * B + 1)) := by positivity
  filter_upwards [hf.small h1s, hg.small h1s, near_one, near_small ht] with e hf1 hg1 he1 he2
  obtain ⟨m, hm⟩ : ∃ m, m = min 1 (c / (3 * (A + B + 2))) := ⟨_, rfl⟩
  rw [← hm] at hf1 hg1 h1s
  have hm1 : m ≤ 1 := by
    rw [hm]
    exact min_le_left _ _
  have hm2 : m * (3 * (A + B + 2)) ≤ c := by
    have : m ≤ c / (3 * (A + B + 2)) := by
      rw [hm]
      exact min_le_right _ _
    rwa [le_div_iff₀ (by positivity)] at this
  have hx : |e| * (3 * (2 * A * B + 1)) ≤ c := by
    rwa [le_div_iff₀ (by positivity)] at he2
  have pf : |c0 + c1 * e + c2 * e ^ 2| ≤ A := by
    rw [hA]
    exact poly_bound he1
  have pg : |d0 + d1 * e + d2 * e ^ 2| ≤ B := by
    rw [hB]
    exact poly_bound he1
  have hc1 : |c1| ≤ A := by
    rw [hA]
    linarith [abs_nonneg c0, abs_nonneg c2]
  have hc2 : |c2| ≤ A := by
    rw [hA]
    linarith [abs_nonneg c0, abs_nonneg c1]
  have hd1 : |d1| ≤ B := by
    rw [hB]
    linarith [abs_nonneg d0, abs_nonneg d2]
  have hd2 : |d2| ≤ B := by
    rw [hB]
    linarith [abs_nonneg d0, abs_nonneg d1]
  obtain ⟨P, hP⟩ : ∃ P, P = c0 + c1 * e + c2 * e ^ 2 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = d0 + d1 * e + d2 * e ^ 2 := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = f e - P := ⟨_, rfl⟩
  obtain ⟨s, hsd⟩ : ∃ s, s = g e - Q := ⟨_, rfl⟩
  have hfe : f e = P + r := by
    rw [hr]
    ring
  have hge : g e = Q + s := by
    rw [hsd]
    ring
  rw [← hP, ← hr] at hf1
  rw [← hQ, ← hsd] at hg1
  rw [← hP] at pf
  rw [← hQ] at pg
  have h2 : (0 : ℝ) ≤ e ^ 2 := sq_nonneg e
  have h21 : e ^ 2 ≤ 1 := by
    have := pow_le_one₀ (n := 2) (abs_nonneg e) he1
    rwa [sq_abs] at this
  have split : f e * g e -
      (c0 * d0 + (c0 * d1 + c1 * d0) * e + (c0 * d2 + c1 * d1 + c2 * d0) * e ^ 2) =
      r * Q + P * s + r * s + e ^ 2 * (e * (c1 * d2 + c2 * d1 + c2 * d2 * e)) := by
    rw [hfe, hge, hP, hQ]
    ring
  have t1 : |r * Q| ≤ m * e ^ 2 * B := by
    rw [abs_mul]
    exact mul_le_mul hf1 pg (abs_nonneg _) (by positivity)
  have t2 : |P * s| ≤ A * (m * e ^ 2) := by
    rw [abs_mul]
    exact mul_le_mul pf hg1 (abs_nonneg _) hA0
  have t3 : |r * s| ≤ m * e ^ 2 := by
    rw [abs_mul]
    have u1 : |r| ≤ 1 := by
      have : m * e ^ 2 ≤ 1 := (mul_le_of_le_one_left h2 hm1).trans h21
      linarith
    have u2 : |r| * |s| ≤ 1 * (m * e ^ 2) := mul_le_mul u1 hg1 (abs_nonneg _) zero_le_one
    linarith
  have t4 : |c1 * d2 + c2 * d1 + c2 * d2 * e| ≤ 3 * (A * B) := by
    have v1 : |c1 * d2| ≤ A * B := by
      rw [abs_mul]
      exact mul_le_mul hc1 hd2 (abs_nonneg _) hA0
    have v2 : |c2 * d1| ≤ A * B := by
      rw [abs_mul]
      exact mul_le_mul hc2 hd1 (abs_nonneg _) hA0
    have v3 : |c2 * d2 * e| ≤ A * B := by
      rw [abs_mul, abs_mul]
      have v4 : |c2| * |d2| ≤ A * B := mul_le_mul hc2 hd2 (abs_nonneg _) hA0
      have v5 : |c2| * |d2| * |e| ≤ |c2| * |d2| :=
        mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) he1
      linarith
    have v6 := abs_add_le (c1 * d2 + c2 * d1) (c2 * d2 * e)
    have v7 := abs_add_le (c1 * d2) (c2 * d1)
    linarith
  have t5 : |e ^ 2 * (e * (c1 * d2 + c2 * d1 + c2 * d2 * e))| ≤ e ^ 2 * (|e| * (3 * (A * B))) := by
    rw [abs_mul, abs_mul, abs_of_nonneg h2]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left t4 (abs_nonneg e)) h2
  change |f e * g e -
      (c0 * d0 + (c0 * d1 + c1 * d0) * e + (c0 * d2 + c1 * d1 + c2 * d0) * e ^ 2)| ≤ c * e ^ 2
  rw [split]
  have w1 := abs_add_le (r * Q + P * s + r * s) (e ^ 2 * (e * (c1 * d2 + c2 * d1 + c2 * d2 * e)))
  have w2 := abs_add_le (r * Q + P * s) (r * s)
  have w3 := abs_add_le (r * Q) (P * s)
  have z1 : m * (A + B + 1) ≤ c / 3 := by
    have : 0 ≤ m := h1s.le
    linarith
  have z2 : |e| * (3 * (A * B)) ≤ c / 2 := by
    have : 0 ≤ |e| := abs_nonneg e
    linarith
  have z3 : m * (A + B + 1) * e ^ 2 ≤ c / 3 * e ^ 2 := mul_le_mul_of_nonneg_right z1 h2
  have z4 : |e| * (3 * (A * B)) * e ^ 2 ≤ c / 2 * e ^ 2 := mul_le_mul_of_nonneg_right z2 h2
  have z5 : 0 ≤ c * e ^ 2 := mul_nonneg hc.le h2
  linarith

theorem Jet.const_mul (c : ℝ) (hf : Jet f c0 c1 c2) :
    Jet (fun e => c * f e) (c * c0) (c * c1) (c * c2) := by
  have h1 : Jet (fun _ : ℝ => c) c 0 0 := jet_of_eq fun e => by ring
  exact (h1.mul hf).coeff (by ring) (by ring) (by ring)

theorem Jet.sub (hf : Jet f c0 c1 c2) (hg : Jet g d0 d1 d2) :
    Jet (fun e => f e - g e) (c0 - d0) (c1 - d1) (c2 - d2) := by
  have h1 := hf.add (hg.const_mul (-1))
  have e1 : (fun e => f e - g e) = fun e => f e + -1 * g e := by
    funext e
    ring
  rw [e1]
  exact h1.coeff (by ring) (by ring) (by ring)

theorem Jet.sq (hf : Jet f c0 c1 c2) :
    Jet (fun e => f e ^ 2) (c0 ^ 2) (2 * c0 * c1) (2 * c0 * c2 + c1 ^ 2) := by
  have e1 : (fun e => f e ^ 2) = fun e => f e * f e := funext fun e => pow_two (f e)
  rw [e1]
  exact (hf.mul hf).coeff (by ring) (by ring) (by ring)

end Basics

section Unique

/-- If c₀ + c₁ ε + c₂ ε² = o(ε²), all coefficients vanish. -/
theorem poly_zero {c0 c1 c2 : ℝ}
    (h : ∀ c : ℝ, 0 < c → ∀ᶠ e : ℝ in 𝓝 0, |c0 + c1 * e + c2 * e ^ 2| ≤ c * e ^ 2) :
    c0 = 0 ∧ c1 = 0 ∧ c2 = 0 := by
  have h0 : c0 = 0 := by
    have h1 := (h 1 one_pos).self_of_nhds
    have h2 : |c0| ≤ 0 := by
      have e1 : c0 + c1 * 0 + c2 * (0 : ℝ) ^ 2 = c0 := by ring
      have e2 : (1 : ℝ) * (0 : ℝ) ^ 2 = 0 := by ring
      rwa [e1, e2] at h1
    exact abs_eq_zero.1 (le_antisymm h2 (abs_nonneg _))
  have pick : ∀ c : ℝ, 0 < c → ∀ r : ℝ, 0 < r →
      ∃ e : ℝ, 0 < e ∧ e ≤ r ∧ |c1 * e + c2 * e ^ 2| ≤ c * e ^ 2 := by
    intro c hc r hr
    have h1 : ∀ᶠ e : ℝ in 𝓝[>] (0 : ℝ), |c0 + c1 * e + c2 * e ^ 2| ≤ c * e ^ 2 :=
      (h c hc).filter_mono nhdsWithin_le_nhds
    have h2 : ∀ᶠ e : ℝ in 𝓝[>] (0 : ℝ), |e| ≤ r := (near_small hr).filter_mono nhdsWithin_le_nhds
    have h3 : ∀ᶠ e : ℝ in 𝓝[>] (0 : ℝ), e ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
    obtain ⟨e, e1, e2, e3⟩ := (h1.and (h2.and h3)).exists
    have e4 : 0 < e := mem_Ioi.1 e3
    rw [abs_of_pos e4] at e2
    rw [h0, zero_add] at e1
    exact ⟨e, e4, e2, e1⟩
  have hc1 : c1 = 0 := by
    by_contra hne
    have hp : 0 < |c1| := abs_pos.2 hne
    have hr : 0 < |c1| / (2 * (1 + |c2|)) := div_pos hp (by positivity)
    obtain ⟨e, e1, e2, e3⟩ := pick 1 one_pos _ hr
    have e4 : e * (2 * (1 + |c2|)) ≤ |c1| := by
      rwa [le_div_iff₀ (by positivity)] at e2
    have e5 : |c1 * e| ≤ |c1 * e + c2 * e ^ 2| + |c2 * e ^ 2| := by
      have := abs_sub (c1 * e + c2 * e ^ 2) (c2 * e ^ 2)
      rwa [add_sub_cancel_right] at this
    rw [abs_mul, abs_of_pos e1, abs_mul, abs_of_nonneg (sq_nonneg e)] at e5
    have e6 : |c1| * e ≤ (1 + |c2|) * e * e := by
      have : (1 + |c2|) * e * e = 1 * e ^ 2 + |c2| * e ^ 2 := by ring
      linarith
    have e7 : |c1| ≤ (1 + |c2|) * e := le_of_mul_le_mul_right e6 e1
    linarith
  refine ⟨h0, hc1, ?_⟩
  by_contra hne
  have hp : 0 < |c2| := abs_pos.2 hne
  obtain ⟨e, e1, -, e3⟩ := pick (|c2| / 2) (half_pos hp) 1 one_pos
  rw [hc1, zero_mul, zero_add, abs_mul, abs_of_nonneg (sq_nonneg e)] at e3
  have e4 : |c2| ≤ |c2| / 2 := le_of_mul_le_mul_right e3 (by positivity)
  linarith

/-- The coefficients of an expansion are unique. -/
theorem Jet.unique {f : ℝ → ℝ} {c0 c1 c2 d0 d1 d2 : ℝ} (h : Jet f c0 c1 c2) (h' : Jet f d0 d1 d2) :
    c0 = d0 ∧ c1 = d1 ∧ c2 = d2 := by
  have h1 := h'.sub h
  have h2 : c0 - d0 = 0 ∧ c1 - d1 = 0 ∧ c2 - d2 = 0 := by
    refine poly_zero ?_
    intro c hc
    filter_upwards [h1.small hc] with e he0
    have he : |f e - f e - (d0 - c0 + (d1 - c1) * e + (d2 - c2) * e ^ 2)| ≤ c * e ^ 2 := he0
    have e1 : f e - f e - (d0 - c0 + (d1 - c1) * e + (d2 - c2) * e ^ 2) =
        c0 - d0 + (c1 - d1) * e + (c2 - d2) * e ^ 2 := by ring
    rwa [e1] at he
  exact ⟨sub_eq_zero.1 h2.1, sub_eq_zero.1 h2.2.1, sub_eq_zero.1 h2.2.2⟩

end Unique

section Insert

/-- **The expansion of Peano.** A function that is differentiable near v, with a derivative that is
differentiable at v, has a second-order expansion there. -/
theorem peano {K K1 : ℝ → ℝ} {k2 v : ℝ} (hK : ∀ᶠ u in 𝓝 v, HasDerivAt K (K1 u) u)
    (hK1 : HasDerivAt K1 k2 v) : Jet (fun x => K (v + x)) (K v) (K1 v) (k2 / 2) := by
  refine jet_of_small ?_
  intro c hc
  have h1 : (fun x : ℝ => K1 (v + x) - K1 v - x • k2) =o[𝓝 (0 : ℝ)] fun x : ℝ => x :=
    hasDerivAt_iff_isLittleO_nhds_zero.1 hK1
  have h2 : ∀ᶠ x : ℝ in 𝓝 0, |K1 (v + x) - K1 v - x * k2| ≤ c * |x| := by
    filter_upwards [(isLittleO_iff.1 h1) hc] with x hx
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul] at hx
  have h3 : ∀ᶠ x : ℝ in 𝓝 0, HasDerivAt K (K1 (v + x)) (v + x) := by
    have c1 : Tendsto (fun x : ℝ => v + x) (𝓝 0) (𝓝 (v + 0)) :=
      (continuous_const.add continuous_id).tendsto 0
    have c2 : Tendsto (fun x : ℝ => v + x) (𝓝 0) (𝓝 v) := by
      rwa [add_zero] at c1
    exact c2.eventually hK
  obtain ⟨d, hd, hball⟩ := Metric.eventually_nhds_iff.1 (h2.and h3)
  have h4 : ∀ᶠ y : ℝ in 𝓝 0, |y| < d := by
    refine Metric.eventually_nhds_iff.2 ⟨d, hd, ?_⟩
    intro y hy
    rwa [Real.dist_eq, sub_zero] at hy
  filter_upwards [h4] with y hy
  have inside : ∀ x ∈ Icc (-|y|) |y|, |K1 (v + x) - K1 v - x * k2| ≤ c * |x| ∧
      HasDerivAt K (K1 (v + x)) (v + x) := by
    intro x hx
    refine hball ?_
    rw [Real.dist_eq, sub_zero]
    exact (abs_le.2 (mem_Icc.1 hx)).trans_lt hy
  have dphi : ∀ x ∈ Icc (-|y|) |y|,
      HasDerivWithinAt (fun x : ℝ => K (v + x) - (K v + K1 v * x + k2 / 2 * x ^ 2))
        (K1 (v + x) - K1 v - x * k2) (Icc (-|y|) |y|) x := by
    intro x hx
    have a1 : HasDerivAt (fun x : ℝ => v + x) 1 x := (hasDerivAt_id' x).const_add v
    have a2 : HasDerivAt (fun x : ℝ => K (v + x)) (K1 (v + x) * 1) x := (inside x hx).2.comp x a1
    have a3 : HasDerivAt (fun x : ℝ => x * x) (1 * x + x * 1) x :=
      (hasDerivAt_id' x).fun_mul (hasDerivAt_id' x)
    have a4 : HasDerivAt (fun x : ℝ => K v + K1 v * x + k2 / 2 * (x * x))
        (K1 v * 1 + k2 / 2 * (1 * x + x * 1)) x :=
      (((hasDerivAt_id' x).const_mul (K1 v)).const_add (K v)).fun_add (a3.const_mul (k2 / 2))
    have a5 : HasDerivAt (fun x : ℝ => K (v + x) - (K v + K1 v * x + k2 / 2 * (x * x)))
        (K1 (v + x) * 1 - (K1 v * 1 + k2 / 2 * (1 * x + x * 1))) x := a2.fun_sub a4
    have a6 : (fun x : ℝ => K (v + x) - (K v + K1 v * x + k2 / 2 * x ^ 2)) =
        fun x : ℝ => K (v + x) - (K v + K1 v * x + k2 / 2 * (x * x)) := by
      funext x
      rw [pow_two]
    rw [a6]
    exact (a5.congr_deriv (by ring)).hasDerivWithinAt
  have bound : ∀ x ∈ Icc (-|y|) |y|, ‖K1 (v + x) - K1 v - x * k2‖ ≤ c * |y| := by
    intro x hx
    rw [Real.norm_eq_abs]
    exact (inside x hx).1.trans (mul_le_mul_of_nonneg_left (abs_le.2 (mem_Icc.1 hx)) hc.le)
  have m0 : (0 : ℝ) ∈ Icc (-|y|) |y| := mem_Icc.2 ⟨neg_nonpos.2 (abs_nonneg y), abs_nonneg y⟩
  have my : y ∈ Icc (-|y|) |y| := mem_Icc.2 (abs_le.1 le_rfl)
  have fin : ‖K (v + y) - (K v + K1 v * y + k2 / 2 * y ^ 2) -
      (K (v + 0) - (K v + K1 v * 0 + k2 / 2 * (0 : ℝ) ^ 2))‖ ≤ c * |y| * ‖y - 0‖ :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le dphi bound
      (convex_Icc (-|y|) |y|) m0 my
  have e1 : K (v + 0) - (K v + K1 v * 0 + k2 / 2 * (0 : ℝ) ^ 2) = 0 := by
    rw [add_zero]
    ring
  rw [e1, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at fin
  have e2 : c * |y| * |y| = c * y ^ 2 := by
    rw [mul_assoc, abs_mul_abs_self, pow_two]
  rwa [e2] at fin

/-- The value of an expansion tends to c₀. -/
theorem Jet.tends {f : ℝ → ℝ} {c0 c1 c2 : ℝ} (h : Jet f c0 c1 c2) : Tendsto f (𝓝 0) (𝓝 c0) := by
  have h1 : (fun e : ℝ => f e - (c0 + c1 * e + c2 * e ^ 2)) =o[𝓝 (0 : ℝ)] fun e : ℝ => e ^ 2 := h
  have p1 : Tendsto (fun e : ℝ => e ^ 2) (𝓝 0) (𝓝 0) := by
    have : Tendsto (fun e : ℝ => e ^ 2) (𝓝 0) (𝓝 ((0 : ℝ) ^ 2)) :=
      (continuous_pow (M := ℝ) 2).tendsto 0
    have e1 : (0 : ℝ) ^ 2 = 0 := by ring
    rwa [e1] at this
  have p2 : Tendsto (fun e : ℝ => f e - (c0 + c1 * e + c2 * e ^ 2)) (𝓝 0) (𝓝 0) :=
    h1.trans_tendsto p1
  have p3 : Tendsto (fun e : ℝ => c0 + c1 * e + c2 * e ^ 2) (𝓝 0) (𝓝 c0) := by
    have c : Continuous fun e : ℝ => c0 + c1 * e + c2 * e ^ 2 := by fun_prop
    have : Tendsto (fun e : ℝ => c0 + c1 * e + c2 * e ^ 2) (𝓝 0)
        (𝓝 (c0 + c1 * 0 + c2 * (0 : ℝ) ^ 2)) := c.tendsto 0
    have e1 : c0 + c1 * 0 + c2 * (0 : ℝ) ^ 2 = c0 := by ring
    rwa [e1] at this
  have p4 := p2.add p3
  rw [zero_add] at p4
  refine p4.congr ?_
  intro e
  ring

/-- **Insertion.** If K has an expansion around v and d(ε) one that starts with d₁ ε, then
K(v + d(ε)) has the expansion with the coefficients of the chain rule. -/
theorem Jet.insert {K d : ℝ → ℝ} {k0 k1 k2 d1 d2 v : ℝ} (hK : Jet (fun x => K (v + x)) k0 k1 k2)
    (hd : Jet d 0 d1 d2) :
    Jet (fun e => K (v + d e)) k0 (k1 * d1) (k1 * d2 + k2 * d1 ^ 2) := by
  have poly : Jet (fun e => k0 + k1 * d e + k2 * d e ^ 2) k0 (k1 * d1) (k1 * d2 + k2 * d1 ^ 2) := by
    have h0 : Jet (fun _ : ℝ => k0) k0 0 0 := jet_of_eq fun e => by ring
    exact ((h0.add (hd.const_mul k1)).add (hd.sq.const_mul k2)).coeff (by ring) (by ring) (by ring)
  have rest : Jet (fun e => K (v + d e) - (k0 + k1 * d e + k2 * d e ^ 2)) 0 0 0 := by
    refine jet_of_small ?_
    intro c hc
    have hC : 0 < c / (|d1| + |d2| + 1) ^ 2 := by positivity
    have h1 : ∀ᶠ e : ℝ in 𝓝 0, |K (v + d e) - (k0 + k1 * d e + k2 * d e ^ 2)| ≤
        c / (|d1| + |d2| + 1) ^ 2 * d e ^ 2 := hd.tends.eventually (hK.small hC)
    filter_upwards [h1, hd.small one_pos, near_one] with e he1 he2 he3
    have e1 : K (v + d e) - (k0 + k1 * d e + k2 * d e ^ 2) - (0 + 0 * e + 0 * e ^ 2) =
        K (v + d e) - (k0 + k1 * d e + k2 * d e ^ 2) := by ring
    change |K (v + d e) - (k0 + k1 * d e + k2 * d e ^ 2) - (0 + 0 * e + 0 * e ^ 2)| ≤ c * e ^ 2
    rw [e1]
    have s1 : |d e| ≤ (|d1| + |d2| + 1) * |e| := by
      have a1 : |d e| ≤ |d e - (0 + d1 * e + d2 * e ^ 2)| + |0 + d1 * e + d2 * e ^ 2| := by
        have := abs_add_le (d e - (0 + d1 * e + d2 * e ^ 2)) (0 + d1 * e + d2 * e ^ 2)
        rwa [sub_add_cancel] at this
      have a2 : |0 + d1 * e + d2 * e ^ 2| ≤ |d1| * |e| + |d2| * e ^ 2 := by
        rw [zero_add]
        have := abs_add_le (d1 * e) (d2 * e ^ 2)
        rwa [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg e)] at this
      have a3 : e ^ 2 ≤ |e| := by
        rw [← sq_abs, pow_two]
        exact mul_le_of_le_one_right (abs_nonneg e) he3
      have a4 : |d2| * e ^ 2 ≤ |d2| * |e| := mul_le_mul_of_nonneg_left a3 (abs_nonneg _)
      have a5 : (|d1| + |d2| + 1) * |e| = |d1| * |e| + |d2| * |e| + |e| := by ring
      linarith
    have s2 : d e ^ 2 ≤ (|d1| + |d2| + 1) ^ 2 * e ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg (d e)) s1 2
      rwa [sq_abs, mul_pow, sq_abs] at this
    have hne : (|d1| + |d2| + 1) ^ 2 ≠ 0 := by positivity
    have s3 : c / (|d1| + |d2| + 1) ^ 2 * ((|d1| + |d2| + 1) ^ 2 * e ^ 2) = c * e ^ 2 := by
      rw [← mul_assoc, div_mul_cancel₀ _ hne]
    calc |K (v + d e) - (k0 + k1 * d e + k2 * d e ^ 2)|
        ≤ c / (|d1| + |d2| + 1) ^ 2 * d e ^ 2 := he1
      _ ≤ c / (|d1| + |d2| + 1) ^ 2 * ((|d1| + |d2| + 1) ^ 2 * e ^ 2) :=
          mul_le_mul_of_nonneg_left s2 hC.le
      _ = c * e ^ 2 := s3
  have sum := rest.add poly
  have e1 : (fun e => K (v + d e)) = fun e =>
      K (v + d e) - (k0 + k1 * d e + k2 * d e ^ 2) + (k0 + k1 * d e + k2 * d e ^ 2) := by
    funext e
    ring
  rw [e1]
  exact sum.coeff (by ring) (by ring) (by ring)

/-- The expansion of e^{cε}. -/
theorem jet_exp (c : ℝ) : Jet (fun e => Real.exp (c * e)) 1 c (c ^ 2 / 2) := by
  have h1 : Jet (fun x => Real.exp (0 + x)) (Real.exp 0) (Real.exp 0) (Real.exp 0 / 2) :=
    peano (K1 := Real.exp) (Eventually.of_forall fun u => Real.hasDerivAt_exp u)
      (Real.hasDerivAt_exp 0)
  have h2 : Jet (fun e : ℝ => c * e) 0 c 0 := jet_of_eq fun e => by ring
  have h3 : Jet (fun e => Real.exp (0 + c * e)) (Real.exp 0) (Real.exp 0 * c)
      (Real.exp 0 * 0 + Real.exp 0 / 2 * c ^ 2) := Jet.insert (K := Real.exp) (v := 0) h1 h2
  have e1 : (fun e => Real.exp (0 + c * e)) = fun e => Real.exp (c * e) := by
    funext e
    rw [zero_add]
  rw [e1] at h3
  refine h3.coeff Real.exp_zero ?_ ?_
  · rw [Real.exp_zero]
    ring
  · rw [Real.exp_zero]
    ring

/-- The expansion of 1/(1 + cε). -/
theorem jet_inv (c : ℝ) : Jet (fun e => (1 + c * e)⁻¹) 1 (-c) (c ^ 2) := by
  have hne : ∀ᶠ u : ℝ in 𝓝 1, u ≠ 0 := continuousAt_id.eventually_ne one_ne_zero
  have h0 : HasDerivAt (fun u : ℝ => -(u ^ 2)⁻¹) 2 1 := by
    have a1 : HasDerivAt (fun u : ℝ => u⁻¹) (-((1 : ℝ) ^ 2)⁻¹) 1 := hasDerivAt_inv one_ne_zero
    have a2 : HasDerivAt (fun u : ℝ => -(u⁻¹ * u⁻¹))
        (-(-((1 : ℝ) ^ 2)⁻¹ * (1 : ℝ)⁻¹ + (1 : ℝ)⁻¹ * -((1 : ℝ) ^ 2)⁻¹)) 1 :=
      (a1.fun_mul a1).fun_neg
    have e1 : (fun u : ℝ => -(u ^ 2)⁻¹) = fun u : ℝ => -(u⁻¹ * u⁻¹) := by
      funext u
      rw [pow_two, mul_inv]
    rw [e1]
    exact a2.congr_deriv (by norm_num)
  have h1 : Jet (fun x : ℝ => (1 + x)⁻¹) (1 : ℝ)⁻¹ (-((1 : ℝ) ^ 2)⁻¹) (2 / 2) :=
    peano (K := fun u : ℝ => u⁻¹) (K1 := fun u : ℝ => -(u ^ 2)⁻¹)
      (hne.mono fun u hu => hasDerivAt_inv hu) h0
  have h2 : Jet (fun e : ℝ => c * e) 0 c 0 := jet_of_eq fun e => by ring
  have h3 : Jet (fun e => (1 + c * e)⁻¹) (1 : ℝ)⁻¹ (-((1 : ℝ) ^ 2)⁻¹ * c)
      (-((1 : ℝ) ^ 2)⁻¹ * 0 + 2 / 2 * c ^ 2) := Jet.insert (K := fun u : ℝ => u⁻¹) (v := 1) h1 h2
  refine h3.coeff ?_ ?_ ?_
  · norm_num
  · norm_num
  · norm_num

end Insert

end QBIR78N921Jets
#print axioms QBIR78N921Jets.Jet.coeff
#print axioms QBIR78N921Jets.jet_poly
#print axioms QBIR78N921Jets.jet_of_eq
#print axioms QBIR78N921Jets.Jet.add
#print axioms QBIR78N921Jets.Jet.small
#print axioms QBIR78N921Jets.jet_of_small
#print axioms QBIR78N921Jets.near_small
#print axioms QBIR78N921Jets.near_one
#print axioms QBIR78N921Jets.poly_bound
#print axioms QBIR78N921Jets.Jet.mul
#print axioms QBIR78N921Jets.Jet.const_mul
#print axioms QBIR78N921Jets.Jet.sub
#print axioms QBIR78N921Jets.Jet.sq
#print axioms QBIR78N921Jets.poly_zero
#print axioms QBIR78N921Jets.Jet.unique
#print axioms QBIR78N921Jets.peano
#print axioms QBIR78N921Jets.Jet.tends
#print axioms QBIR78N921Jets.Jet.insert
#print axioms QBIR78N921Jets.jet_exp
#print axioms QBIR78N921Jets.jet_inv

namespace QBIR79N13C
open scoped BigOperators
set_option maxHeartbeats 8000000
theorem radial_integrating_factor (n : ℕ) (w : ℝ → ℝ) (r : ℝ)
    (hw : DifferentiableAt ℝ w r) :
    HasDerivAt (fun s => s^(n+1)*w s)
      (r^n*(r*deriv w r+(n+1:ℕ)*w r)) r := by
  have hp : HasDerivAt (fun s : ℝ => s^(n+1)) ((n+1:ℕ)*r^n) r := by
    simpa using (hasDerivAt_pow (n+1) r)
  apply (hp.mul hw.hasDerivAt).congr_deriv
  rw [pow_succ]
  ring

theorem radial_transport_unique (n : ℕ) (F u v : ℝ → ℝ)
    (hu : Differentiable ℝ u) (hv : Differentiable ℝ v)
    (he : ∀ r, r*deriv u r+(n+1:ℕ)*u r=F r)
    (hf : ∀ r, r*deriv v r+(n+1:ℕ)*v r=F r) : u=v := by
  have hd (r : ℝ) : HasDerivAt (fun s => s^(n+1)*u s-s^(n+1)*v s) 0 r := by
    have h := (radial_integrating_factor n u r (hu r)).sub
      (radial_integrating_factor n v r (hv r))
    rw [he r,hf r,sub_self] at h
    exact h
  funext r
  have h := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) r 0
  have hzero : (0:ℝ)^(n+1)=0 := by simp
  rw [hzero,zero_mul,zero_mul,sub_self] at h
  by_cases hr : r=0
  · subst r
    have h1 := he 0
    have h2 := hf 0
    have hn : (0:ℝ)<(n+1:ℕ) := by positivity
    simp only [zero_mul,zero_add] at h1 h2
    exact mul_left_cancel₀ (ne_of_gt hn) (h1.trans h2.symm)
  · have hh : r^(n+1)*(u r-v r)=0 := by
      rw [mul_sub]
      exact h
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ hr))

/-- Normalization by the pole coefficient U removes the geometric
expansion term from the radial Hadamard transport equation. -/
theorem hadamard_transport_normalize (n : ℕ) (r U Up w wp B S : ℝ)
    (hU : 2*r*Up+(B-4)*U=0)
    (hV : 2*r*(Up*w+U*wp)+(B+2*(n:ℝ)-2)*(U*w)=S) :
    2*U*(r*wp+(n+1:ℕ)*w)=S := by
  push_cast
  calc
    _ = (2*r*(Up*w+U*wp)+(B+2*(n:ℝ)-2)*(U*w)) - w*(2*r*Up+(B-4)*U) := by ring
    _ = S := by rw [hU,hV,mul_zero,sub_zero]

theorem hadamard_transport_coincidence (n : ℕ) (V Vp S : ℝ)
    (h : 2*0*Vp+(4+2*(n:ℝ)-2)*V=S) :
    V=S/(2*((n:ℝ)+1)) := by
  have hn : (2*((n:ℝ)+1))≠0 := by positivity
  apply (eq_div_iff hn).2
  nlinarith

/-- First logarithmic transport coefficient at coincidence; the differential
input P U must itself be calculated from the geometric pole coefficient. -/
theorem v0_from_transport (V Vp PU : ℝ)
    (h : 2*0*Vp+(4+2*(0:ℝ)-2)*V= -PU) : V= -PU/2 := by
  linarith

/-- Second logarithmic coefficient; this exposes rather than assumes the
missing covariant derivative P v0. -/
theorem v1_from_transport (V Vp PV0 : ℝ)
    (h : 2*0*Vp+(4+2*(1:ℝ)-2)*V= -PV0) : V= -PV0/4 := by
  linarith


-- The same integrating factor works for a real normed vector space,
-- including complex four-spinor matrices viewed as a real space.
section VectorTransport
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem vector_integrating_factor (n : ℕ) (w : ℝ → E) (r : ℝ)
    (hw : DifferentiableAt ℝ w r) :
    HasDerivAt (fun s => s^(n+1) • w s)
      (r^n • (r • deriv w r + ((n:ℝ)+1) • w r)) r := by
  have hp : HasDerivAt (fun s : ℝ => s^(n+1)) (((n:ℝ)+1)*r^n) r := by
    simpa using (hasDerivAt_pow (n+1) r)
  apply (hp.smul hw.hasDerivAt).congr_deriv
  simp only [smul_add,smul_smul,pow_succ]
  module

theorem vector_radial_unique (n : ℕ) (F u v : ℝ → E)
    (hu : Differentiable ℝ u) (hv : Differentiable ℝ v)
    (he : ∀ r, r • deriv u r + ((n:ℝ)+1) • u r = F r)
    (hf : ∀ r, r • deriv v r + ((n:ℝ)+1) • v r = F r) : u = v := by
  have hd (r : ℝ) : HasDerivAt (fun s => s^(n+1) • u s - s^(n+1) • v s) 0 r := by
    have h := (vector_integrating_factor n u r (hu r)).sub (vector_integrating_factor n v r (hv r))
    rw [he r,hf r,sub_self] at h
    exact h
  funext r
  have h := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) r 0
  have hz : (0:ℝ)^(n+1)=0 := by simp
  rw [hz,zero_smul,zero_smul,sub_self] at h
  by_cases hr : r=0
  · subst r
    have h₁ := he 0
    have h₂ := hf 0
    simp only [zero_smul,zero_add] at h₁ h₂
    have hn : ((n:ℝ)+1) ≠ 0 := by positivity
    have hh : ((n:ℝ)+1) • (u 0-v 0)=0 := by rw [smul_sub,h₁,h₂,sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hh).resolve_left hn)
  · have hh : r^(n+1) • (u r-v r)=0 := by rw [smul_sub]; exact h
    exact sub_eq_zero.mp ((smul_eq_zero.mp hh).resolve_left (pow_ne_zero _ hr))

theorem vector_radial_coincidence (n : ℕ) (F u : ℝ → E)
    (h : ∀ r, r • deriv u r + ((n:ℝ)+1) • u r = F r) :
    u 0 = (((n:ℝ)+1)⁻¹) • F 0 := by
  have hh := h 0
  simp only [zero_smul,zero_add] at hh
  rw [← hh,smul_smul,inv_mul_cancel₀ (by positivity : ((n:ℝ)+1) ≠ 0),one_smul]

-- Construct and check the unique regular solution for a monomial source.
def monomialSolution (n j : ℕ) (A : E) (r : ℝ) : E :=
  (r^j / ((n:ℝ)+(j:ℝ)+1)) • A

theorem monomial_solution_derivative (n j : ℕ) (A : E) (r : ℝ) :
    HasDerivAt (monomialSolution n j A)
      (((j:ℝ)*r^(j-1)/((n:ℝ)+(j:ℝ)+1)) • A) r := by
  unfold monomialSolution
  exact ((hasDerivAt_pow j r).div_const ((n:ℝ)+(j:ℝ)+1)).smul_const A

theorem monomial_solution_transport (n j : ℕ) (A : E) (r : ℝ) :
    r • deriv (monomialSolution n j A) r + ((n:ℝ)+1) • monomialSolution n j A r = r^j • A := by
  rw [(monomial_solution_derivative n j A r).deriv,monomialSolution,smul_smul,smul_smul,← add_smul]
  congr 1
  have hden : ((n:ℝ)+(j:ℝ)+1) ≠ 0 := by positivity
  cases j with
  | zero => simp; field_simp [hden]
  | succ j =>
    simp only [Nat.cast_succ,Nat.succ_sub_one]
    rw [pow_succ]
    field_simp [hden]; ring

theorem monomial_solution_differentiable (n j : ℕ) (A : E) : Differentiable ℝ (monomialSolution n j A) :=
  fun r => (monomial_solution_derivative n j A r).differentiableAt

theorem monomial_solution_unique (n j : ℕ) (A : E) (u : ℝ → E) (hu : Differentiable ℝ u)
    (h : ∀ r, r • deriv u r + ((n:ℝ)+1) • u r = r^j • A) : u = monomialSolution n j A :=
  vector_radial_unique n (fun r => r^j • A) u _ hu (monomial_solution_differentiable n j A) h (monomial_solution_transport n j A)

end VectorTransport
end QBIR79N13C
#print axioms QBIR79N13C.radial_integrating_factor
#print axioms QBIR79N13C.radial_transport_unique
#print axioms QBIR79N13C.hadamard_transport_normalize
#print axioms QBIR79N13C.hadamard_transport_coincidence
#print axioms QBIR79N13C.v0_from_transport
#print axioms QBIR79N13C.v1_from_transport
#print axioms QBIR79N13C.vector_integrating_factor
#print axioms QBIR79N13C.vector_radial_unique
#print axioms QBIR79N13C.vector_radial_coincidence
#print axioms QBIR79N13C.monomial_solution_derivative
#print axioms QBIR79N13C.monomial_solution_transport
#print axioms QBIR79N13C.monomial_solution_differentiable
#print axioms QBIR79N13C.monomial_solution_unique

namespace QBIR79N1706RadialLine
open Set Filter
open scoped Topology
set_option maxHeartbeats 4000000

noncomputable def rr (c x : ℝ) : ℝ := Real.sqrt (x * x + c)
noncomputable def uu (c x : ℝ) : ℝ := x / rr c x
noncomputable def ww (c x : ℝ) : ℝ := c / (rr c x * rr c x * rr c x)
noncomputable def vv (c x : ℝ) : ℝ := 1 / rr c x

theorem rr_cont (c : ℝ) : Continuous (rr c) := by
  unfold rr
  fun_prop

theorem rr_sq {c : ℝ} (hc : 0 ≤ c) (x : ℝ) : rr c x * rr c x = x * x + c :=
  Real.mul_self_sqrt (add_nonneg (mul_self_nonneg x) hc)

theorem rr_pos {c ρ x : ℝ} (ρ0 : 0 < ρ) (hx : ρ ≤ rr c x) : 0 < x * x + c :=
  Real.sqrt_pos.1 (ρ0.trans_le hx)

/-! ### The four rules -/

theorem d_rr {c x : ℝ} (hx : 0 < x * x + c) : HasDerivAt (rr c) (uu c x) x := by
  have h1 : HasDerivAt (fun y => y * y + c) (1 * x + x * 1) x :=
    ((hasDerivAt_id' x).fun_mul (hasDerivAt_id' x)).add_const c
  have h2 := (Real.hasDerivAt_sqrt hx.ne').comp x h1
  have hs : Real.sqrt (x * x + c) ≠ 0 := (Real.sqrt_pos.2 hx).ne'
  refine h2.congr_deriv ?_
  unfold uu rr
  field_simp
  ring

theorem d_uu {c x : ℝ} (hc : 0 ≤ c) (hx : 0 < x * x + c) : HasDerivAt (uu c) (ww c x) x := by
  have hs : rr c x ≠ 0 := (Real.sqrt_pos.2 hx).ne'
  have h := (hasDerivAt_id' x).div (d_rr hx) hs
  refine h.congr_deriv ?_
  have h2 := rr_sq hc x
  unfold uu ww
  generalize rr c x = R at hs h2 ⊢
  rw [show c = R * R - x * x by linarith]
  field_simp

theorem d_ww {c x : ℝ} (hx : 0 < x * x + c) :
    HasDerivAt (ww c) (-3 * uu c x * ww c x * vv c x) x := by
  have hs : rr c x ≠ 0 := (Real.sqrt_pos.2 hx).ne'
  have d := d_rr hx
  have h3 : rr c x * rr c x * rr c x ≠ 0 := mul_ne_zero (mul_ne_zero hs hs) hs
  have h := (hasDerivAt_const x c).div ((d.fun_mul d).fun_mul d) h3
  refine h.congr_deriv ?_
  unfold uu ww vv
  generalize rr c x = R at hs h3 ⊢
  field_simp
  ring

theorem d_vv {c x : ℝ} (hx : 0 < x * x + c) :
    HasDerivAt (vv c) (-(uu c x) * vv c x * vv c x) x := by
  have hs : rr c x ≠ 0 := (Real.sqrt_pos.2 hx).ne'
  have h := (hasDerivAt_const x (1 : ℝ)).div (d_rr hx) hs
  refine h.congr_deriv ?_
  unfold uu vv
  generalize rr c x = R at hs ⊢
  field_simp
  ring

/-! ### The chain -/

/-- Away from r < ρ the derivative is computed, near r < ρ everything vanishes. -/
theorem step_deriv {g g' : ℝ → ℝ} {c ρ : ℝ} (hz : ∀ y, rr c y < ρ → g y = 0)
    (hz' : ∀ y, rr c y < ρ → g' y = 0) (hd : ∀ x, ρ ≤ rr c x → HasDerivAt g (g' x) x)
    (x : ℝ) : HasDerivAt g (g' x) x := by
  by_cases h : rr c x < ρ
  · have ev : ∀ᶠ y in 𝓝 x, rr c y < ρ := (rr_cont c).continuousAt.eventually (Iio_mem_nhds h)
    rw [hz' x h]
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [ev] with y hy
    exact hz y hy
  · exact hd x (not_lt.1 h)

section Chain

variable {Φ Φ1 Φ2 Φ3 Φ4 : ℝ → ℝ} {c ρ : ℝ}

noncomputable def g1 (Φ1 : ℝ → ℝ) (c x : ℝ) : ℝ := Φ1 (rr c x) * uu c x

noncomputable def g2 (Φ1 Φ2 : ℝ → ℝ) (c x : ℝ) : ℝ :=
  Φ2 (rr c x) * (uu c x * uu c x) + Φ1 (rr c x) * ww c x

noncomputable def g3 (Φ1 Φ2 Φ3 : ℝ → ℝ) (c x : ℝ) : ℝ :=
  Φ3 (rr c x) * (uu c x * uu c x * uu c x) + 3 * (Φ2 (rr c x) * (uu c x * ww c x)) -
    3 * (Φ1 (rr c x) * (uu c x * ww c x * vv c x))

noncomputable def g4 (Φ1 Φ2 Φ3 Φ4 : ℝ → ℝ) (c x : ℝ) : ℝ :=
  Φ4 (rr c x) * (uu c x * uu c x * (uu c x * uu c x)) +
    6 * (Φ3 (rr c x) * (uu c x * uu c x * ww c x)) + 3 * (Φ2 (rr c x) * (ww c x * ww c x)) -
    12 * (Φ2 (rr c x) * (uu c x * uu c x * ww c x * vv c x)) -
    3 * (Φ1 (rr c x) * (ww c x * ww c x * vv c x)) +
    12 * (Φ1 (rr c x) * (uu c x * uu c x * ww c x * (vv c x * vv c x)))

/-- **The chain of derivatives along a line.** -/
theorem radial_chain (hc : 0 ≤ c) (ρ0 : 0 < ρ)
    (d0 : ∀ s, HasDerivAt Φ (Φ1 s) s) (d1 : ∀ s, HasDerivAt Φ1 (Φ2 s) s)
    (d2 : ∀ s, HasDerivAt Φ2 (Φ3 s) s) (d3 : ∀ s, HasDerivAt Φ3 (Φ4 s) s)
    (z0 : ∀ s, s < ρ → Φ s = 0) (z1 : ∀ s, s < ρ → Φ1 s = 0) (z2 : ∀ s, s < ρ → Φ2 s = 0)
    (z3 : ∀ s, s < ρ → Φ3 s = 0) (z4 : ∀ s, s < ρ → Φ4 s = 0) :
    (∀ x, HasDerivAt (fun x => Φ (rr c x)) (g1 Φ1 c x) x) ∧
    (∀ x, HasDerivAt (g1 Φ1 c) (g2 Φ1 Φ2 c x) x) ∧
    (∀ x, HasDerivAt (g2 Φ1 Φ2 c) (g3 Φ1 Φ2 Φ3 c x) x) ∧
    (∀ x, HasDerivAt (g3 Φ1 Φ2 Φ3 c) (g4 Φ1 Φ2 Φ3 Φ4 c x) x) := by
  have dP : ∀ {F F' : ℝ → ℝ}, (∀ s, HasDerivAt F (F' s) s) → ∀ x, 0 < x * x + c →
      HasDerivAt (fun y => F (rr c y)) (F' (rr c x) * uu c x) x :=
    fun {F F'} dF x hx => (dF (rr c x)).comp x (d_rr hx)
  refine ⟨step_deriv (c := c) (ρ := ρ) (fun y hy => z0 _ hy)
      (fun y hy => by unfold g1; rw [z1 _ hy, zero_mul]) (fun x hx => ?_),
    step_deriv (c := c) (ρ := ρ) (fun y hy => by unfold g1; rw [z1 _ hy, zero_mul])
      (fun y hy => by unfold g2; rw [z1 _ hy, z2 _ hy]; ring) (fun x hx => ?_),
    step_deriv (c := c) (ρ := ρ) (fun y hy => by unfold g2; rw [z1 _ hy, z2 _ hy]; ring)
      (fun y hy => by unfold g3; rw [z1 _ hy, z2 _ hy, z3 _ hy]; ring) (fun x hx => ?_),
    step_deriv (c := c) (ρ := ρ) (fun y hy => by unfold g3; rw [z1 _ hy, z2 _ hy, z3 _ hy]; ring)
      (fun y hy => by unfold g4; rw [z1 _ hy, z2 _ hy, z3 _ hy, z4 _ hy]; ring)
      (fun x hx => ?_)⟩
  · exact dP d0 x (rr_pos ρ0 hx)
  · have p := rr_pos ρ0 hx
    have h := (dP d1 x p).fun_mul (d_uu hc p)
    exact h.congr_deriv (by unfold g2; ring)
  · have p := rr_pos ρ0 hx
    have dU := d_uu hc p
    have h := ((dP d2 x p).fun_mul (dU.fun_mul dU)).fun_add ((dP d1 x p).fun_mul (d_ww p))
    exact h.congr_deriv (by unfold g3; ring)
  · have p := rr_pos ρ0 hx
    have dU := d_uu hc p
    have dW := d_ww p
    have dV := d_vv p
    have h := (((dP d3 x p).fun_mul ((dU.fun_mul dU).fun_mul dU)).fun_add
      (((dP d2 x p).fun_mul (dU.fun_mul dW)).const_mul 3)).fun_sub
      (((dP d1 x p).fun_mul ((dU.fun_mul dW).fun_mul dV)).const_mul 3)
    exact h.congr_deriv (by unfold g4; ring)

/-! ### The bound -/

theorem uu_sq {c x : ℝ} (hc : 0 ≤ c) (hx : 0 < x * x + c) : uu c x * uu c x ≤ 1 := by
  have hs : rr c x ≠ 0 := (Real.sqrt_pos.2 hx).ne'
  have h2 := rr_sq hc x
  have e : uu c x * uu c x = x * x / (rr c x * rr c x) := by
    unfold uu
    exact div_mul_div_comm x (rr c x) x (rr c x)
  rw [e, h2]
  exact div_le_one_of_le₀ (by linarith) hx.le

theorem vv_le {c ρ x : ℝ} (ρ0 : 0 < ρ) (hx : ρ ≤ rr c x) : vv c x ≤ 1 / ρ := by
  unfold vv
  exact one_div_le_one_div_of_le ρ0 hx

theorem vv_pos {c ρ x : ℝ} (ρ0 : 0 < ρ) (hx : ρ ≤ rr c x) : 0 < vv c x := by
  unfold vv
  exact one_div_pos.2 (ρ0.trans_le hx)

theorem ww_le {c ρ x : ℝ} (hc : 0 ≤ c) (ρ0 : 0 < ρ) (hx : ρ ≤ rr c x) :
    0 ≤ ww c x ∧ ww c x ≤ vv c x := by
  have p := rr_pos ρ0 hx
  have r0 : 0 < rr c x := ρ0.trans_le hx
  have h2 := rr_sq hc x
  constructor
  · unfold ww
    positivity
  · unfold ww vv
    rw [div_le_div_iff₀ (by positivity) r0]
    have : c * rr c x ≤ 1 * (rr c x * rr c x * rr c x) := by
      rw [one_mul, h2]
      nlinarith [mul_nonneg (mul_self_nonneg x) r0.le]
    exact this

theorem abs_sub_two (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  have q := abs_add_le a (-b)
  rwa [← sub_eq_add_neg, abs_neg] at q

/-- A term Φ times a nonnegative monomial. -/
theorem term_le {a m A B : ℝ} (ha : |a| ≤ A) (m0 : 0 ≤ m) (mB : m ≤ B) : |a * m| ≤ A * B := by
  rw [abs_mul a m, abs_of_nonneg m0]
  exact mul_le_mul ha mB m0 ((abs_nonneg a).trans ha)

/-- **The bound of the fourth derivative.** -/
theorem radial_bound (hc : 0 ≤ c) (ρ0 : 0 < ρ) {M1 M2 M3 M4 : ℝ}
    (b1 : ∀ s, |Φ1 s| ≤ M1) (b2 : ∀ s, |Φ2 s| ≤ M2) (b3 : ∀ s, |Φ3 s| ≤ M3)
    (b4 : ∀ s, |Φ4 s| ≤ M4)
    (z1 : ∀ s, s < ρ → Φ1 s = 0) (z2 : ∀ s, s < ρ → Φ2 s = 0)
    (z3 : ∀ s, s < ρ → Φ3 s = 0) (z4 : ∀ s, s < ρ → Φ4 s = 0) (x : ℝ) :
    |g4 Φ1 Φ2 Φ3 Φ4 c x| ≤ M4 + 6 * M3 / ρ + 15 * M2 / ρ ^ 2 + 15 * M1 / ρ ^ 3 := by
  have M10 : 0 ≤ M1 := (abs_nonneg _).trans (b1 0)
  have M20 : 0 ≤ M2 := (abs_nonneg _).trans (b2 0)
  have M30 : 0 ≤ M3 := (abs_nonneg _).trans (b3 0)
  have M40 : 0 ≤ M4 := (abs_nonneg _).trans (b4 0)
  have rhs0 : 0 ≤ M4 + 6 * M3 / ρ + 15 * M2 / ρ ^ 2 + 15 * M1 / ρ ^ 3 := by positivity
  by_cases h : rr c x < ρ
  · have e : g4 Φ1 Φ2 Φ3 Φ4 c x = 0 := by
      unfold g4
      rw [z1 _ h, z2 _ h, z3 _ h, z4 _ h]
      ring
    rw [e, abs_zero]
    exact rhs0
  rw [not_lt] at h
  have p := rr_pos ρ0 h
  have U2 := uu_sq hc p
  have U0 : 0 ≤ uu c x * uu c x := mul_self_nonneg _
  obtain ⟨W0, WV⟩ := ww_le hc ρ0 h
  have V1 := vv_le ρ0 h
  have V0 := (vv_pos ρ0 h).le
  have iρ : 0 < 1 / ρ := one_div_pos.2 ρ0
  have W1 : ww c x ≤ 1 / ρ := WV.trans V1
  -- six terms
  have qU : uu c x * uu c x * (uu c x * uu c x) ≤ 1 := by
    have q := mul_le_mul U2 U2 U0 zero_le_one
    rwa [one_mul] at q
  have qUW : uu c x * uu c x * ww c x ≤ 1 / ρ := by
    have q := mul_le_mul U2 W1 W0 zero_le_one
    rwa [one_mul] at q
  have qWW : ww c x * ww c x ≤ 1 / ρ * (1 / ρ) := mul_le_mul W1 W1 W0 iρ.le
  have qVV : vv c x * vv c x ≤ 1 / ρ * (1 / ρ) := mul_le_mul V1 V1 V0 iρ.le
  have t1 := term_le (b4 (rr c x)) (mul_nonneg U0 U0) qU
  have t2 := term_le (b3 (rr c x)) (mul_nonneg U0 W0) qUW
  have t3 := term_le (b2 (rr c x)) (mul_nonneg W0 W0) qWW
  have t4 := term_le (b2 (rr c x)) (mul_nonneg (mul_nonneg U0 W0) V0)
    (mul_le_mul qUW V1 V0 iρ.le)
  have t5 := term_le (b1 (rr c x)) (mul_nonneg (mul_nonneg W0 W0) V0)
    (mul_le_mul qWW V1 V0 (mul_pos iρ iρ).le)
  have t6 := term_le (b1 (rr c x)) (mul_nonneg (mul_nonneg U0 W0) (mul_nonneg V0 V0))
    (mul_le_mul qUW qVV (mul_nonneg V0 V0) iρ.le)
  have e2 : M4 + 6 * M3 / ρ + 15 * M2 / ρ ^ 2 + 15 * M1 / ρ ^ 3 =
      M4 * 1 + 6 * (M3 * (1 / ρ)) + 3 * (M2 * (1 / ρ * (1 / ρ))) +
        12 * (M2 * (1 / ρ * (1 / ρ))) + 3 * (M1 * (1 / ρ * (1 / ρ) * (1 / ρ))) +
        12 * (M1 * (1 / ρ * (1 / ρ * (1 / ρ)))) := by
    have ρne : ρ ≠ 0 := ρ0.ne'
    field_simp
    ring
  rw [e2]
  unfold g4
  have a1 := abs_add_le (Φ4 (rr c x) * (uu c x * uu c x * (uu c x * uu c x)) +
    6 * (Φ3 (rr c x) * (uu c x * uu c x * ww c x)) + 3 * (Φ2 (rr c x) * (ww c x * ww c x)) -
    12 * (Φ2 (rr c x) * (uu c x * uu c x * ww c x * vv c x)) -
    3 * (Φ1 (rr c x) * (ww c x * ww c x * vv c x)))
    (12 * (Φ1 (rr c x) * (uu c x * uu c x * ww c x * (vv c x * vv c x))))
  have a2 := abs_sub_two (Φ4 (rr c x) * (uu c x * uu c x * (uu c x * uu c x)) +
    6 * (Φ3 (rr c x) * (uu c x * uu c x * ww c x)) + 3 * (Φ2 (rr c x) * (ww c x * ww c x)) -
    12 * (Φ2 (rr c x) * (uu c x * uu c x * ww c x * vv c x)))
    (3 * (Φ1 (rr c x) * (ww c x * ww c x * vv c x)))
  have a3 := abs_sub_two (Φ4 (rr c x) * (uu c x * uu c x * (uu c x * uu c x)) +
    6 * (Φ3 (rr c x) * (uu c x * uu c x * ww c x)) + 3 * (Φ2 (rr c x) * (ww c x * ww c x)))
    (12 * (Φ2 (rr c x) * (uu c x * uu c x * ww c x * vv c x)))
  have a4 := abs_add_le (Φ4 (rr c x) * (uu c x * uu c x * (uu c x * uu c x)) +
    6 * (Φ3 (rr c x) * (uu c x * uu c x * ww c x)))
    (3 * (Φ2 (rr c x) * (ww c x * ww c x)))
  have a5 := abs_add_le (Φ4 (rr c x) * (uu c x * uu c x * (uu c x * uu c x)))
    (6 * (Φ3 (rr c x) * (uu c x * uu c x * ww c x)))
  have m2 : |6 * (Φ3 (rr c x) * (uu c x * uu c x * ww c x))| ≤ 6 * (M3 * (1 / ρ)) := by
    rw [abs_mul (6 : ℝ) _, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    linarith
  have m3 : |3 * (Φ2 (rr c x) * (ww c x * ww c x))| ≤ 3 * (M2 * (1 / ρ * (1 / ρ))) := by
    rw [abs_mul (3 : ℝ) _, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    linarith
  have m4 : |12 * (Φ2 (rr c x) * (uu c x * uu c x * ww c x * vv c x))| ≤
      12 * (M2 * (1 / ρ * (1 / ρ))) := by
    rw [abs_mul (12 : ℝ) _, abs_of_pos (by norm_num : (0 : ℝ) < 12)]
    linarith
  have m5 : |3 * (Φ1 (rr c x) * (ww c x * ww c x * vv c x))| ≤
      3 * (M1 * (1 / ρ * (1 / ρ) * (1 / ρ))) := by
    rw [abs_mul (3 : ℝ) _, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    linarith
  have m6 : |12 * (Φ1 (rr c x) * (uu c x * uu c x * ww c x * (vv c x * vv c x)))| ≤
      12 * (M1 * (1 / ρ * (1 / ρ * (1 / ρ)))) := by
    rw [abs_mul (12 : ℝ) _, abs_of_pos (by norm_num : (0 : ℝ) < 12)]
    linarith
  linarith

end Chain

end QBIR79N1706RadialLine
#print axioms QBIR79N1706RadialLine.rr_cont
#print axioms QBIR79N1706RadialLine.rr_sq
#print axioms QBIR79N1706RadialLine.rr_pos
#print axioms QBIR79N1706RadialLine.d_rr
#print axioms QBIR79N1706RadialLine.d_uu
#print axioms QBIR79N1706RadialLine.d_ww
#print axioms QBIR79N1706RadialLine.d_vv
#print axioms QBIR79N1706RadialLine.step_deriv
#print axioms QBIR79N1706RadialLine.radial_chain
#print axioms QBIR79N1706RadialLine.uu_sq
#print axioms QBIR79N1706RadialLine.vv_le
#print axioms QBIR79N1706RadialLine.vv_pos
#print axioms QBIR79N1706RadialLine.ww_le
#print axioms QBIR79N1706RadialLine.abs_sub_two
#print axioms QBIR79N1706RadialLine.term_le
#print axioms QBIR79N1706RadialLine.radial_bound

namespace QBIR79N340VaryingEnergy
open Set Filter
open scoped Topology
set_option maxHeartbeats 1000000

/-! ### Dark energy that changes with time

The density ρ is any function of time: dark energy, dust and radiation together. D is its derivative
with respect to log a, so D ≤ 0 means w ≥ -1 for the total content. The term q is a further source,
for example the back reaction of the Dirac modes. No constant Λ appears. -/

/-- A function with derivative ≤ 0 falls. -/
theorem drop_le {f f' : ℝ → ℝ} {s r : ℝ} (hsr : s ≤ r)
    (hd : ∀ x ∈ Icc s r, HasDerivAt f (f' x) x) (h : ∀ x ∈ Icc s r, f' x ≤ 0) : f r ≤ f s := by
  have hdiff : DifferentiableOn ℝ f (interior (Icc s r)) := fun u hu =>
    (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt
  have hneg : ∀ u ∈ interior (Icc s r), deriv f u ≤ 0 := fun u hu => by
    rw [(hd u (interior_subset hu)).deriv]
    exact h u (interior_subset hu)
  exact antitoneOn_of_deriv_nonpos (convex_Icc s r)
    (fun u hu => (hd u hu).continuousAt.continuousWithinAt) hdiff hneg ⟨le_refl _, hsr⟩
    ⟨hsr, le_refl _⟩ hsr

/-- The equation for the expansion rate H in cosmic time with R² term, any density ρ and any
source q. -/
structure Vary (α e : ℝ) (H H1 H2 ρ D q : ℝ → ℝ) : Prop where
  curv : 0 < α
  pos : ∀ t ∈ Icc 0 e, 0 < H t
  dH : ∀ t ∈ Icc 0 e, HasDerivAt H (H1 t) t
  dH1 : ∀ t ∈ Icc 0 e, HasDerivAt H1 (H2 t) t
  dρ : ∀ t ∈ Icc 0 e, HasDerivAt ρ (H t * D t) t
  eqn : ∀ t ∈ Icc 0 e, H t ^ 2 + α * (36 * (H t * H2 t) + 108 * (H t ^ 2 * H1 t) -
    18 * H1 t ^ 2) = ρ t + q t

/-- The energy that replaces the distance to de Sitter. It contains no constant Λ. -/
noncomputable def load (α H H1 ρ : ℝ) : ℝ := (18 * α * H1 ^ 2 + H ^ 2 + ρ) / H

theorem load_mul {α H H1 ρ : ℝ} (hH : 0 < H) :
    load α H H1 ρ * H = 18 * α * H1 ^ 2 + H ^ 2 + ρ := div_mul_cancel₀ _ hH.ne'

section Run

variable {α e : ℝ} {H H1 H2 ρ D q : ℝ → ℝ}

theorem Vary.mono {s : ℝ} (S : Vary α e H H1 H2 ρ D q) (hs : s ≤ e) : Vary α s H H1 H2 ρ D q :=
  ⟨S.curv, fun t ht => S.pos t ⟨ht.1, ht.2.trans hs⟩, fun t ht => S.dH t ⟨ht.1, ht.2.trans hs⟩,
    fun t ht => S.dH1 t ⟨ht.1, ht.2.trans hs⟩, fun t ht => S.dρ t ⟨ht.1, ht.2.trans hs⟩,
    fun t ht => S.eqn t ⟨ht.1, ht.2.trans hs⟩⟩

/-- **The exact balance.** Only friction, the change of the density and the source appear. -/
theorem d_load (S : Vary α e H H1 H2 ρ D q) {t : ℝ} (ht : t ∈ Icc 0 e) :
    HasDerivAt (fun s : ℝ => load α (H s) (H1 s) (ρ s))
      (-(108 * α * H1 t ^ 2) + D t + q t * H1 t / H t ^ 2) t := by
  have hp := (S.pos t ht).ne'
  have a1 : HasDerivAt (fun s : ℝ => 18 * α * H1 s ^ 2) (18 * α * (2 * H1 t * H2 t)) t := by
    have h : HasDerivAt (fun s : ℝ => H1 s ^ 2) (2 * H1 t * H2 t) t := by
      refine ((S.dH1 t ht).fun_pow 2).congr_deriv ?_
      norm_num
    exact h.const_mul (18 * α)
  have a2 : HasDerivAt (fun s : ℝ => H s ^ 2) (2 * H t * H1 t) t := by
    refine ((S.dH t ht).fun_pow 2).congr_deriv ?_
    norm_num
  have a3 : HasDerivAt (fun s : ℝ => 18 * α * H1 s ^ 2 + H s ^ 2 + ρ s)
      (18 * α * (2 * H1 t * H2 t) + 2 * H t * H1 t + H t * D t) t :=
    (a1.fun_add a2).fun_add (S.dρ t ht)
  have a4 := a3.fun_div (S.dH t ht) hp
  refine a4.congr_deriv ?_
  rw [div_eq_iff (pow_ne_zero 2 hp)]
  have i2 : q t * H1 t / H t ^ 2 * H t ^ 2 = q t * H1 t := div_mul_cancel₀ _ (pow_ne_zero 2 hp)
  linear_combination H1 t * S.eqn t ht - i2

/-- Friction absorbs the source up to a term that is quadratic in the source. -/
theorem source_split {α H h q s : ℝ} (hα : 0 < α) (hH : 0 < H)
    (hq : q ^ 2 ≤ 432 * α * H ^ 4 * s) : q * h / H ^ 2 ≤ 108 * α * h ^ 2 + s := by
  have h2 : 0 < H ^ 2 := pow_pos hH 2
  have hc : 0 < 432 * α * H ^ 2 := mul_pos (by linarith) h2
  rw [div_le_iff₀ h2]
  refine le_of_mul_le_mul_left ?_ hc
  have k := sq_nonneg (216 * α * h * H ^ 2 - q)
  have e1 : (216 * α * h * H ^ 2 - q) ^ 2 =
      432 * α * H ^ 2 * (108 * α * h ^ 2 * H ^ 2) - 432 * α * H ^ 2 * (q * h) + q ^ 2 := by ring
  have e2 : 432 * α * H ^ 2 * ((108 * α * h ^ 2 + s) * H ^ 2) =
      432 * α * H ^ 2 * (108 * α * h ^ 2 * H ^ 2) + 432 * α * H ^ 4 * s := by ring
  rw [e1] at k
  rw [e2]
  linarith

/-- The rate of the energy is at most the rate of the density plus the square of the source. -/
theorem load_step (S : Vary α e H H1 H2 ρ D q) {t s : ℝ} (ht : t ∈ Icc 0 e)
    (hq : q t ^ 2 ≤ 432 * α * H t ^ 4 * s) :
    -(108 * α * H1 t ^ 2) + D t + q t * H1 t / H t ^ 2 ≤ D t + s := by
  have h := source_split (h := H1 t) S.curv (S.pos t ht) hq
  linarith

/-- The energy grows at most at the rate c if the density and the source allow it. -/
theorem load_rate (S : Vary α e H H1 H2 ρ D q) {σ : ℝ → ℝ} {c t : ℝ} (ht : t ∈ Icc 0 e)
    (hq : ∀ x ∈ Icc 0 t, q x ^ 2 ≤ 432 * α * H x ^ 4 * σ x) (hc : ∀ x ∈ Icc 0 t, D x + σ x ≤ c) :
    load α (H t) (H1 t) (ρ t) ≤ load α (H 0) (H1 0) (ρ 0) + c * t := by
  have inn : ∀ x ∈ Icc 0 t, x ∈ Icc 0 e := fun x hx => ⟨hx.1, hx.2.trans ht.2⟩
  have h := drop_le (f := fun x : ℝ => load α (H x) (H1 x) (ρ x) - c * x)
    (f' := fun x : ℝ => -(108 * α * H1 x ^ 2) + D x + q x * H1 x / H x ^ 2 - c * 1) ht.1
    (fun x hx => (d_load S (inn x hx)).fun_sub ((hasDerivAt_id' x).const_mul c))
    (fun x hx => by
      have h1 := load_step S (inn x hx) (hq x hx)
      have h2 := hc x hx
      linarith)
  rw [mul_zero, sub_zero] at h
  linarith

/-- **For w ≥ -1 the energy never grows.** The density may fall in any way. -/
theorem load_falls (S : Vary α e H H1 H2 ρ D q) (hq : ∀ x ∈ Icc 0 e, q x = 0)
    (hD : ∀ x ∈ Icc 0 e, D x ≤ 0) {t : ℝ} (ht : t ∈ Icc 0 e) :
    load α (H t) (H1 t) (ρ t) ≤ load α (H 0) (H1 0) (ρ 0) := by
  have inn : ∀ x ∈ Icc 0 t, x ∈ Icc 0 e := fun x hx => ⟨hx.1, hx.2.trans ht.2⟩
  have h := load_rate S (σ := fun _ => 0) (c := 0) ht
    (fun x hx => by
      rw [hq x (inn x hx), mul_zero]
      norm_num)
    (fun x hx => by
      have h1 := hD x (inn x hx)
      linarith)
  linarith

/-- **The energy with a density that may also grow (w < -1).** Here k bounds the logarithmic growth
of the density per time and V is its integral; W is the integral of the source. Nothing has to be
small, and no lower bound of the rate of the density is needed. -/
theorem load_growth (S : Vary α e H H1 H2 ρ D q) {V k W σ : ℝ → ℝ}
    (dV : ∀ x ∈ Icc 0 e, HasDerivAt V (k x) x) (k0 : ∀ x ∈ Icc 0 e, 0 ≤ k x)
    (dW : ∀ x ∈ Icc 0 e, HasDerivAt W (σ x) x) (s0 : ∀ x ∈ Icc 0 e, 0 ≤ σ x)
    (grow : ∀ x ∈ Icc 0 e, H x * D x ≤ k x * ρ x)
    (hq : ∀ x ∈ Icc 0 e, q x ^ 2 ≤ 432 * α * H x ^ 4 * σ x) {t : ℝ} (ht : t ∈ Icc 0 e) :
    load α (H t) (H1 t) (ρ t) ≤
      Real.exp (V t - V 0) * (load α (H 0) (H1 0) (ρ 0) + (W t - W 0)) := by
  have inn : ∀ x ∈ Icc 0 t, x ∈ Icc 0 e := fun x hx => ⟨hx.1, hx.2.trans ht.2⟩
  have dE : ∀ x ∈ Icc 0 e, HasDerivAt (fun y : ℝ => Real.exp (V 0 - V y))
      (Real.exp (V 0 - V x) * -k x) x := fun x hx => ((dV x hx).const_sub (V 0)).exp
  have h := drop_le
    (f := fun x : ℝ => load α (H x) (H1 x) (ρ x) * Real.exp (V 0 - V x) - W x)
    (f' := fun x : ℝ => (-(108 * α * H1 x ^ 2) + D x + q x * H1 x / H x ^ 2) *
      Real.exp (V 0 - V x) + load α (H x) (H1 x) (ρ x) * (Real.exp (V 0 - V x) * -k x) - σ x) ht.1
    (fun x hx => ((d_load S (inn x hx)).fun_mul (dE x (inn x hx))).fun_sub (dW x (inn x hx)))
    (fun x hx => by
      have hx1 := inn x hx
      have p := S.pos x hx1
      have h1 := load_step S hx1 (hq x hx1)
      have h2 : D x ≤ k x * load α (H x) (H1 x) (ρ x) := by
        refine le_of_mul_le_mul_left ?_ p
        have m := load_mul (α := α) (H1 := H1 x) (ρ := ρ x) p
        have z : 0 ≤ 18 * α * H1 x ^ 2 + H x ^ 2 :=
          add_nonneg (mul_nonneg (by linarith [S.curv]) (sq_nonneg _)) (sq_nonneg _)
        have z2 := mul_nonneg (k0 x hx1) z
        have e1 : H x * (k x * load α (H x) (H1 x) (ρ x)) =
            k x * (18 * α * H1 x ^ 2 + H x ^ 2) + k x * ρ x := by
          linear_combination k x * m
        rw [e1]
        linarith [grow x hx1]
      have h3 : V 0 ≤ V x := by
        have g := drop_le (f := fun y : ℝ => -V y) (f' := fun y : ℝ => -k y) hx.1
          (fun y hy => (dV y ⟨hy.1, hy.2.trans hx1.2⟩).fun_neg)
          (fun y hy => by
            have g1 := k0 y ⟨hy.1, hy.2.trans hx1.2⟩
            linarith)
        linarith
      have E0 := Real.exp_pos (V 0 - V x)
      have E1 : Real.exp (V 0 - V x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      have h4 := mul_le_mul_of_nonneg_right
        (show -(108 * α * H1 x ^ 2) + D x + q x * H1 x / H x ^ 2 ≤
          k x * load α (H x) (H1 x) (ρ x) + σ x by linarith) E0.le
      have h5 := mul_le_mul_of_nonneg_left E1 (s0 x hx1)
      have e2 : (k x * load α (H x) (H1 x) (ρ x) + σ x) * Real.exp (V 0 - V x) =
          σ x * Real.exp (V 0 - V x) -
            load α (H x) (H1 x) (ρ x) * (Real.exp (V 0 - V x) * -k x) := by ring
      rw [e2] at h4
      linarith)
  rw [sub_self, Real.exp_zero, mul_one] at h
  have E0 := Real.exp_pos (V t - V 0)
  have h6 := mul_le_mul_of_nonneg_left
    (show load α (H t) (H1 t) (ρ t) * Real.exp (V 0 - V t) ≤
      load α (H 0) (H1 0) (ρ 0) + (W t - W 0) by linarith) E0.le
  have e3 : Real.exp (V t - V 0) * Real.exp (V 0 - V t) = 1 := by
    rw [← Real.exp_add]
    have e4 : V t - V 0 + (V 0 - V t) = 0 := by ring
    rw [e4, Real.exp_zero]
  have e5 : Real.exp (V t - V 0) * (load α (H t) (H1 t) (ρ t) * Real.exp (V 0 - V t)) =
      load α (H t) (H1 t) (ρ t) := by
    linear_combination load α (H t) (H1 t) (ρ t) * e3
  rw [e5] at h6
  exact h6

/-- A bound of the energy bounds the rate from above, and the density by the rate. -/
theorem load_box {α H H1 ρ M : ℝ} (hα : 0 < α) (hH : 0 < H) (hρ : 0 ≤ ρ)
    (h : load α H H1 ρ ≤ M) : H ≤ M ∧ ρ ≤ M * H ∧ 18 * α * H1 ^ 2 ≤ M * H := by
  have h1 := mul_le_mul_of_nonneg_right h hH.le
  rw [load_mul hH] at h1
  have h2 : 0 ≤ 18 * α * H1 ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have h3 := sq_nonneg H
  refine ⟨le_of_mul_le_mul_right ?_ hH, by linarith, by linarith⟩
  have e : H * H = H ^ 2 := by ring
  linarith

/-- **The rate stays between two numbers as long as the density does not fall to zero.** -/
theorem load_floor {α H H1 ρ M m : ℝ} (hα : 0 < α) (hH : 0 < H) (hm : 0 < m) (hρ : m ≤ ρ)
    (h : load α H H1 ρ ≤ M) : 0 < M ∧ m / M ≤ H ∧ H ≤ M := by
  obtain ⟨h1, h2, -⟩ := load_box hα hH (hm.le.trans hρ) h
  have M0 : 0 < M := hH.trans_le h1
  refine ⟨M0, ?_, h1⟩
  rw [div_le_iff₀ M0]
  linarith

/-! ### The scale factor -/

/-- A lower bound of the rate gives exponential growth. -/
theorem scale_low {a : ℝ → ℝ} {h t : ℝ} (ht : 0 ≤ t)
    (da : ∀ x ∈ Icc 0 t, HasDerivAt a (a x * H x) x) (pa : ∀ x ∈ Icc 0 t, 0 < a x)
    (hh : ∀ x ∈ Icc 0 t, h ≤ H x) : a 0 * Real.exp (h * t) ≤ a t := by
  have dE : ∀ x, HasDerivAt (fun y : ℝ => Real.exp (-h * y)) (Real.exp (-h * x) * (-h * 1)) x :=
    fun x => ((hasDerivAt_id' x).const_mul (-h)).exp
  have g := drop_le (f := fun x : ℝ => -(a x * Real.exp (-h * x)))
    (f' := fun x : ℝ => -(a x * H x * Real.exp (-h * x) + a x * (Real.exp (-h * x) * (-h * 1))))
    ht (fun x hx => ((da x hx).fun_mul (dE x)).fun_neg) (fun x hx => by
      have z := mul_nonneg (mul_nonneg (pa x hx).le (Real.exp_pos (-h * x)).le)
        (sub_nonneg.2 (hh x hx))
      have e : a x * H x * Real.exp (-h * x) + a x * (Real.exp (-h * x) * (-h * 1)) =
          a x * Real.exp (-h * x) * (H x - h) := by ring
      rw [e]
      linarith)
  rw [mul_zero, Real.exp_zero, mul_one] at g
  have E0 := Real.exp_pos (h * t)
  have k := mul_le_mul_of_nonneg_right (neg_le_neg_iff.1 g) E0.le
  have e2 : Real.exp (-h * t) * Real.exp (h * t) = 1 := by
    rw [← Real.exp_add]
    have e3 : -h * t + h * t = 0 := by ring
    rw [e3, Real.exp_zero]
  have e4 : a t * Real.exp (-h * t) * Real.exp (h * t) = a t := by
    linear_combination a t * e2
  rw [e4] at k
  exact k

/-- Conformal time c, with c' = 1 / a, stays below c(0) + 1 / (a(0) h) for ever. -/
theorem conformal_bound {a c : ℝ → ℝ} {h t : ℝ} (ht : 0 ≤ t) (hh0 : 0 < h)
    (da : ∀ x ∈ Icc 0 t, HasDerivAt a (a x * H x) x) (pa : ∀ x ∈ Icc 0 t, 0 < a x)
    (hh : ∀ x ∈ Icc 0 t, h ≤ H x) (dc : ∀ x ∈ Icc 0 t, HasDerivAt c (a x)⁻¹ x) :
    c t ≤ c 0 + (a 0 * h)⁻¹ := by
  have a0 := pa 0 ⟨le_refl _, ht⟩
  have dE : ∀ x, HasDerivAt (fun y : ℝ => Real.exp (-h * y)) (Real.exp (-h * x) * (-h * 1)) x :=
    fun x => ((hasDerivAt_id' x).const_mul (-h)).exp
  have p0 : 0 < (a 0 * h)⁻¹ := inv_pos.2 (mul_pos a0 hh0)
  have g := drop_le (f := fun x : ℝ => c x + (a 0 * h)⁻¹ * Real.exp (-h * x))
    (f' := fun x : ℝ => (a x)⁻¹ + (a 0 * h)⁻¹ * (Real.exp (-h * x) * (-h * 1)))
    ht (fun x hx => (dc x hx).fun_add ((dE x).const_mul _)) (fun x hx => by
      have low := scale_low (H := H) (a := a) (h := h) hx.1
        (fun y hy => da y ⟨hy.1, hy.2.trans hx.2⟩) (fun y hy => pa y ⟨hy.1, hy.2.trans hx.2⟩)
        (fun y hy => hh y ⟨hy.1, hy.2.trans hx.2⟩)
      have E0 := Real.exp_pos (h * x)
      have k := inv_anti₀ (mul_pos a0 E0) low
      have e1 : Real.exp (-h * x) = (Real.exp (h * x))⁻¹ := by
        rw [← Real.exp_neg]
        congr 1
        ring
      have e2 : (a 0 * h)⁻¹ * (Real.exp (-h * x) * (-h * 1)) =
          -((a 0)⁻¹ * (Real.exp (h * x))⁻¹) := by
        rw [e1, mul_inv]
        have e3 : h⁻¹ * h = 1 := inv_mul_cancel₀ hh0.ne'
        linear_combination (-((a 0)⁻¹ * (Real.exp (h * x))⁻¹)) * e3
      rw [e2, ← mul_inv]
      linarith)
  rw [mul_zero, Real.exp_zero, mul_one] at g
  have z := mul_pos p0 (Real.exp_pos (-h * t))
  linarith

/-- Exponential growth goes to infinity. -/
theorem scale_infinite {a : ℝ → ℝ} {a0 h : ℝ} (ha : 0 < a0) (hh : 0 < h)
    (low : ∀ t, 0 ≤ t → a0 * Real.exp (h * t) ≤ a t) : Tendsto a atTop atTop := by
  have h1 : Tendsto (fun t : ℝ => a0 * h * t) atTop atTop :=
    tendsto_id.const_mul_atTop (mul_pos ha hh)
  refine tendsto_atTop_mono' atTop ?_ h1
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have h2 := Real.add_one_le_exp (h * t)
  have h3 := mul_le_mul_of_nonneg_left h2 ha.le
  have h4 := low t ht
  have e : a0 * (h * t + 1) = a0 * h * t + a0 := by ring
  linarith

end Run

/-! ### Dark energy as a function of the scale factor -/

/-- The density as a function r of the scale factor. -/
theorem profile_rate {a H r r1 : ℝ → ℝ} {t : ℝ} (da : HasDerivAt a (a t * H t) t)
    (hr : HasDerivAt r (r1 (a t)) (a t)) :
    HasDerivAt (fun s : ℝ => r (a s)) (H t * (a t * r1 (a t))) t := by
  have h := hr.comp t da
  refine h.congr_deriv ?_
  ring

/-- **A scalar field as dark energy.** The density of a homogeneous field φ with any potential U
changes at the rate -3 φ'², so its equation of state never goes below -1. -/
theorem quintessence_rate {φ φ1 H U U1 : ℝ → ℝ} {t : ℝ} (d1 : HasDerivAt φ (φ1 t) t)
    (d2 : HasDerivAt φ1 (-(3 * H t * φ1 t) - U1 (φ t)) t) (dU : HasDerivAt U (U1 (φ t)) (φ t)) :
    HasDerivAt (fun s : ℝ => φ1 s * φ1 s / 2 + U (φ s)) (H t * -(3 * φ1 t ^ 2)) t := by
  have h1 : HasDerivAt (fun s : ℝ => φ1 s * φ1 s / 2)
      (((-(3 * H t * φ1 t) - U1 (φ t)) * φ1 t + φ1 t * (-(3 * H t * φ1 t) - U1 (φ t))) / 2) t :=
    (d2.fun_mul d2).div_const 2
  have h0 := dU.comp t d1
  have h2 : HasDerivAt (fun s : ℝ => U (φ s)) (U1 (φ t) * φ1 t) t := h0
  refine (h1.fun_add h2).congr_deriv ?_
  ring

/-- **Eternal expansion without a cosmological constant.** The density may vary in any way, also
with w < -1 for some time. It has to stay above a positive number m, its total logarithmic growth
has to be at most G, and the source has to be integrable with total B. Then for all times the rate
lies between m / M and M with the explicit number M = exp(G) (load(0) + B), the scale factor goes to
infinity, and this takes only a finite conformal time. -/
theorem expands_forever {α m G B : ℝ} {a c H H1 H2 ρ D q V k W σ : ℝ → ℝ}
    (S : ∀ e, 0 ≤ e → Vary α e H H1 H2 ρ D q) (hm : 0 < m) (hρ : ∀ t, 0 ≤ t → m ≤ ρ t)
    (dV : ∀ t, 0 ≤ t → HasDerivAt V (k t) t) (k0 : ∀ t, 0 ≤ t → 0 ≤ k t)
    (dW : ∀ t, 0 ≤ t → HasDerivAt W (σ t) t) (s0 : ∀ t, 0 ≤ t → 0 ≤ σ t)
    (grow : ∀ t, 0 ≤ t → H t * D t ≤ k t * ρ t)
    (hq : ∀ t, 0 ≤ t → q t ^ 2 ≤ 432 * α * H t ^ 4 * σ t)
    (hG : ∀ t, 0 ≤ t → V t - V 0 ≤ G) (hB : ∀ t, 0 ≤ t → W t - W 0 ≤ B)
    (da : ∀ t, 0 ≤ t → HasDerivAt a (a t * H t) t) (pa : ∀ t, 0 ≤ t → 0 < a t)
    (dc : ∀ t, 0 ≤ t → HasDerivAt c (a t)⁻¹ t) :
    ∃ M : ℝ, M = Real.exp G * (load α (H 0) (H1 0) (ρ 0) + B) ∧ 0 < M ∧
      (∀ t, 0 ≤ t → m / M ≤ H t ∧ H t ≤ M) ∧ Tendsto a atTop atTop ∧
      ∀ t, 0 ≤ t → c t ≤ c 0 + (a 0 * (m / M))⁻¹ := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = Real.exp G * (load α (H 0) (H1 0) (ρ 0) + B) := ⟨_, rfl⟩
  have z0 : (0 : ℝ) ≤ 0 := le_refl _
  have S0 := S 0 z0
  have p0 := S0.pos 0 ⟨z0, z0⟩
  have L0 : 0 < load α (H 0) (H1 0) (ρ 0) := by
    have b := load_floor (H1 := H1 0) S0.curv p0 hm (hρ 0 z0) (le_refl _)
    exact b.1
  have B0 : 0 ≤ B := by
    have h := hB 0 z0
    rw [sub_self] at h
    exact h
  have key : ∀ t, 0 ≤ t → load α (H t) (H1 t) (ρ t) ≤ M := by
    intro t ht
    have g := load_growth (S t ht) (fun x hx => dV x hx.1) (fun x hx => k0 x hx.1)
      (fun x hx => dW x hx.1) (fun x hx => s0 x hx.1) (fun x hx => grow x hx.1)
      (fun x hx => hq x hx.1) (t := t) ⟨ht, le_refl _⟩
    have g1 : Real.exp (V t - V 0) ≤ Real.exp G := Real.exp_le_exp.2 (hG t ht)
    have g2 := mul_le_mul_of_nonneg_left
      (show load α (H 0) (H1 0) (ρ 0) + (W t - W 0) ≤ load α (H 0) (H1 0) (ρ 0) + B by
        linarith [hB t ht]) (Real.exp_pos (V t - V 0)).le
    have g3 := mul_le_mul_of_nonneg_right g1
      (show 0 ≤ load α (H 0) (H1 0) (ρ 0) + B by linarith)
    rw [hM]
    linarith
  have box : ∀ t, 0 ≤ t → 0 < M ∧ m / M ≤ H t ∧ H t ≤ M := fun t ht =>
    load_floor S0.curv ((S t ht).pos t ⟨ht, le_refl _⟩) hm (hρ t ht) (key t ht)
  have M0 := (box 0 z0).1
  have h0 : 0 < m / M := div_pos hm M0
  refine ⟨M, hM, M0, fun t ht => (box t ht).2, ?_, fun t ht => ?_⟩
  · exact scale_infinite (pa 0 z0) h0 fun t ht => scale_low (H := H) ht
      (fun x hx => da x hx.1) (fun x hx => pa x hx.1) (fun x hx => (box x hx.1).2.1)
  · exact conformal_bound (H := H) ht h0 (fun x hx => da x hx.1) (fun x hx => pa x hx.1)
      (fun x hx => (box x hx.1).2.1) (fun x hx => dc x hx.1)

end QBIR79N340VaryingEnergy
#print axioms QBIR79N340VaryingEnergy.drop_le
#print axioms QBIR79N340VaryingEnergy.load_mul
#print axioms QBIR79N340VaryingEnergy.Vary
#print axioms QBIR79N340VaryingEnergy.d_load
#print axioms QBIR79N340VaryingEnergy.source_split
#print axioms QBIR79N340VaryingEnergy.load_step
#print axioms QBIR79N340VaryingEnergy.load_rate
#print axioms QBIR79N340VaryingEnergy.load_falls
#print axioms QBIR79N340VaryingEnergy.load_growth
#print axioms QBIR79N340VaryingEnergy.load_box
#print axioms QBIR79N340VaryingEnergy.load_floor
#print axioms QBIR79N340VaryingEnergy.scale_low
#print axioms QBIR79N340VaryingEnergy.conformal_bound
#print axioms QBIR79N340VaryingEnergy.scale_infinite
#print axioms QBIR79N340VaryingEnergy.profile_rate
#print axioms QBIR79N340VaryingEnergy.quintessence_rate
#print axioms QBIR79N340VaryingEnergy.expands_forever

namespace QBIR81N200ModeRemainder
open Set Filter
open scoped Topology
set_option maxHeartbeats 1000000

/-! ### A growth estimate without a Gronwall constant -/

theorem sqrt_shift {a ε : ℝ} (ha : 0 ≤ a) (hε : 0 ≤ ε) :
    Real.sqrt (a + ε ^ 2) ≤ Real.sqrt a + ε := by
  have h1 := Real.sq_sqrt ha
  have h2 := mul_nonneg hε (Real.sqrt_nonneg a)
  refine Real.sqrt_le_iff.2 ⟨add_nonneg (Real.sqrt_nonneg a) hε, ?_⟩
  have e : (Real.sqrt a + ε) ^ 2 = Real.sqrt a ^ 2 + 2 * (ε * Real.sqrt a) + ε ^ 2 := by ring
  rw [e, h1]
  linarith

/-- If N ≥ 0 and N' ≤ 2 P √N, then √N grows at most with speed P. -/
theorem growth {N N' : ℝ → ℝ} {e P : ℝ} (hP : 0 ≤ P) (hc : ContinuousOn N (Icc 0 e))
    (hd : ∀ t ∈ Ioo 0 e, HasDerivAt N (N' t) t) (h0 : ∀ t ∈ Icc 0 e, 0 ≤ N t)
    (hb : ∀ t ∈ Ioo 0 e, N' t ≤ 2 * P * Real.sqrt (N t)) {t : ℝ} (ht : t ∈ Icc 0 e) :
    Real.sqrt (N t) ≤ Real.sqrt (N 0) + P * t := by
  have z0 : (0 : ℝ) ∈ Icc 0 e := ⟨le_refl _, ht.1.trans ht.2⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hp : ∀ s ∈ Icc 0 e, 0 < N s + ε ^ 2 := fun s hs =>
    add_pos_of_nonneg_of_pos (h0 s hs) (pow_pos hε 2)
  have hcf : ContinuousOn (fun s : ℝ => Real.sqrt (N s + ε ^ 2) - P * s) (Icc 0 e) :=
    ((hc.add continuousOn_const).sqrt).sub (continuousOn_const.mul continuousOn_id)
  have hdf : ∀ s ∈ Ioo 0 e, HasDerivAt (fun r : ℝ => Real.sqrt (N r + ε ^ 2) - P * r)
      (N' s / (2 * Real.sqrt (N s + ε ^ 2)) - P) s := by
    intro s hs
    have h1 : HasDerivAt (fun r : ℝ => N r + ε ^ 2) (N' s) s := (hd s hs).add_const (ε ^ 2)
    have h2 := h1.sqrt (hp s ⟨hs.1.le, hs.2.le⟩).ne'
    have h3 : HasDerivAt (fun r : ℝ => P * r) P s := by
      have h := (hasDerivAt_id' s).const_mul P
      rw [mul_one] at h
      exact h
    exact h2.sub h3
  have hdiff : DifferentiableOn ℝ (fun s : ℝ => Real.sqrt (N s + ε ^ 2) - P * s)
      (interior (Icc 0 e)) := by
    rw [interior_Icc]
    exact fun s hs => (hdf s hs).differentiableAt.differentiableWithinAt
  have hneg : ∀ s ∈ interior (Icc 0 e),
      deriv (fun s : ℝ => Real.sqrt (N s + ε ^ 2) - P * s) s ≤ 0 := by
    rw [interior_Icc]
    intro s hs
    rw [(hdf s hs).deriv]
    have hs2 : s ∈ Icc 0 e := ⟨hs.1.le, hs.2.le⟩
    have a1 := hb s hs
    have a2 : Real.sqrt (N s) ≤ Real.sqrt (N s + ε ^ 2) :=
      Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
    have a3 := Real.sqrt_pos.2 (hp s hs2)
    have a4 := mul_le_mul_of_nonneg_left a2 hP
    have a5 : N' s / (2 * Real.sqrt (N s + ε ^ 2)) ≤ P := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    linarith
  have h5 := antitoneOn_of_deriv_nonpos (convex_Icc 0 e) hcf hdiff hneg z0 ht ht.1
  have h6 : Real.sqrt (N t + ε ^ 2) - P * t ≤ Real.sqrt (N 0 + ε ^ 2) - P * 0 := h5
  have h7 : Real.sqrt (N t) ≤ Real.sqrt (N t + ε ^ 2) :=
    Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
  have h8 := sqrt_shift (h0 0 z0) hε.le
  rw [mul_zero, sub_zero] at h6
  linarith

/-! ### One Dirac mode with a time dependent mass, up to the bang -/

/-- The Bloch vector (x, y, z) of one mode with momentum k > 0 and mass M on the interval from 0
to e. The mass has three derivatives inside; M, M1, M2 are continuous up to the end points. -/
structure ModeSol (k e : ℝ) (M M1 M2 M3 x y z : ℝ → ℝ) : Prop where
  kpos : 0 < k
  cM : ContinuousOn M (Icc 0 e)
  cM1 : ContinuousOn M1 (Icc 0 e)
  cM2 : ContinuousOn M2 (Icc 0 e)
  cx : ContinuousOn x (Icc 0 e)
  cy : ContinuousOn y (Icc 0 e)
  cz : ContinuousOn z (Icc 0 e)
  dM : ∀ t ∈ Ioo 0 e, HasDerivAt M (M1 t) t
  dM1 : ∀ t ∈ Ioo 0 e, HasDerivAt M1 (M2 t) t
  dM2 : ∀ t ∈ Ioo 0 e, HasDerivAt M2 (M3 t) t
  dx : ∀ t ∈ Ioo 0 e, HasDerivAt x (-(2 * k * y t)) t
  dy : ∀ t ∈ Ioo 0 e, HasDerivAt y (2 * k * x t - 2 * M t * z t) t
  dz : ∀ t ∈ Ioo 0 e, HasDerivAt z (2 * M t * y t) t
  sphere : x 0 * x 0 + y 0 * y 0 + z 0 * z 0 = 1

/-- Third order coefficient of the adiabatic vector. -/
noncomputable def third (M M2 : ℝ) : ℝ := M2 / 4 + M * M * M / 2

/-- Its derivative. -/
noncomputable def drive (M M1 M3 : ℝ) : ℝ := M3 / 4 + 3 * (M * M * M1) / 2

/-- The three deviations from the adiabatic vector; q is the inverse momentum. -/
noncomputable def XX (q M M2 x : ℝ) : ℝ := x + M * q - third M M2 * (q * q * q)
noncomputable def YY (q M1 y : ℝ) : ℝ := y - M1 * (q * q) / 2
noncomputable def TT (q M z : ℝ) : ℝ := 2 * (1 + z) - M * M * (q * q)

/-- The size of the deviation. -/
noncomputable def size (X Y T : ℝ) : ℝ := X * X + Y * Y + T * T / 4

theorem size_nonneg (X Y T : ℝ) : 0 ≤ size X Y T := by
  unfold size
  have h1 := mul_self_nonneg X
  have h2 := mul_self_nonneg Y
  have h3 := mul_self_nonneg T
  linarith

theorem size_abs (X Y T : ℝ) :
    |X| ≤ Real.sqrt (size X Y T) ∧ |Y| ≤ Real.sqrt (size X Y T) ∧
      |T| ≤ 2 * Real.sqrt (size X Y T) := by
  have h1 := mul_self_nonneg X
  have h2 := mul_self_nonneg Y
  have h3 := mul_self_nonneg T
  refine ⟨Real.abs_le_sqrt ?_, Real.abs_le_sqrt ?_, ?_⟩
  · unfold size
    rw [sq]
    linarith
  · unfold size
    rw [sq]
    linarith
  · have h4 : |T / 2| ≤ Real.sqrt (size X Y T) := by
      refine Real.abs_le_sqrt ?_
      unfold size
      have e : (T / 2) ^ 2 = T * T / 4 := by ring
      rw [e]
      linarith
    rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)] at h4
    linarith

section Mode

variable {k e : ℝ} {M M1 M2 M3 x y z : ℝ → ℝ}

theorem d_cube (S : ModeSol k e M M1 M2 M3 x y z) {t : ℝ} (ht : t ∈ Ioo 0 e) :
    HasDerivAt (fun s : ℝ => third (M s) (M2 s)) (drive (M t) (M1 t) (M3 t)) t := by
  have h1 := S.dM t ht
  have h2 : HasDerivAt (fun s : ℝ => M s * M s) _ t := h1.mul h1
  have h3 : HasDerivAt (fun s : ℝ => M s * M s * M s) _ t := h2.mul h1
  have h4 : HasDerivAt (fun s : ℝ => M2 s / 4 + M s * M s * M s / 2) _ t :=
    ((S.dM2 t ht).div_const 4).add (h3.div_const 2)
  refine h4.congr_deriv ?_
  unfold drive
  ring

theorem d_XX (S : ModeSol k e M M1 M2 M3 x y z) {t : ℝ} (ht : t ∈ Ioo 0 e) :
    HasDerivAt (fun s : ℝ => XX k⁻¹ (M s) (M2 s) (x s))
      (-(2 * k * YY k⁻¹ (M1 t) (y t)) - drive (M t) (M1 t) (M3 t) * (k⁻¹ * k⁻¹ * k⁻¹)) t := by
  have hq : k * k⁻¹ = 1 := mul_inv_cancel₀ S.kpos.ne'
  have h : HasDerivAt (fun s : ℝ => x s + M s * k⁻¹ - third (M s) (M2 s) * (k⁻¹ * k⁻¹ * k⁻¹)) _ t :=
    ((S.dx t ht).add ((S.dM t ht).mul_const k⁻¹)).sub
      ((d_cube S ht).mul_const (k⁻¹ * k⁻¹ * k⁻¹))
  refine h.congr_deriv ?_
  unfold YY
  linear_combination (-(M1 t * k⁻¹)) * hq

theorem d_YY (S : ModeSol k e M M1 M2 M3 x y z) {t : ℝ} (ht : t ∈ Ioo 0 e) :
    HasDerivAt (fun s : ℝ => YY k⁻¹ (M1 s) (y s))
      (2 * k * XX k⁻¹ (M t) (M2 t) (x t) - M t * TT k⁻¹ (M t) (z t)) t := by
  have hq : k * k⁻¹ = 1 := mul_inv_cancel₀ S.kpos.ne'
  have h : HasDerivAt (fun s : ℝ => y s - M1 s * (k⁻¹ * k⁻¹) / 2) _ t :=
    (S.dy t ht).sub (((S.dM1 t ht).mul_const (k⁻¹ * k⁻¹)).div_const 2)
  refine h.congr_deriv ?_
  unfold XX TT third
  linear_combination (-(2 * M t) + M2 t * (k⁻¹ * k⁻¹) / 2 + M t * M t * M t * (k⁻¹ * k⁻¹)) * hq

theorem d_TT (S : ModeSol k e M M1 M2 M3 x y z) {t : ℝ} (ht : t ∈ Ioo 0 e) :
    HasDerivAt (fun s : ℝ => TT k⁻¹ (M s) (z s)) (4 * M t * YY k⁻¹ (M1 t) (y t)) t := by
  have h1 := S.dM t ht
  have h2 : HasDerivAt (fun s : ℝ => M s * M s) _ t := h1.mul h1
  have h : HasDerivAt (fun s : ℝ => 2 * (1 + z s) - M s * M s * (k⁻¹ * k⁻¹)) _ t :=
    (((S.dz t ht).const_add 1).const_mul 2).sub (h2.mul_const (k⁻¹ * k⁻¹))
  refine h.congr_deriv ?_
  unfold YY
  ring

/-- **Exact balance.** The size of the deviation changes only through the derivative of the third
order term; momentum and mass drop out. -/
theorem d_size (S : ModeSol k e M M1 M2 M3 x y z) {t : ℝ} (ht : t ∈ Ioo 0 e) :
    HasDerivAt (fun s : ℝ => size (XX k⁻¹ (M s) (M2 s) (x s)) (YY k⁻¹ (M1 s) (y s))
        (TT k⁻¹ (M s) (z s)))
      (-(2 * XX k⁻¹ (M t) (M2 t) (x t) * (drive (M t) (M1 t) (M3 t) * (k⁻¹ * k⁻¹ * k⁻¹)))) t := by
  have h1 := d_XX S ht
  have h2 := d_YY S ht
  have h3 := d_TT S ht
  have a1 : HasDerivAt (fun s : ℝ => XX k⁻¹ (M s) (M2 s) (x s) * XX k⁻¹ (M s) (M2 s) (x s)) _ t :=
    h1.mul h1
  have a2 : HasDerivAt (fun s : ℝ => YY k⁻¹ (M1 s) (y s) * YY k⁻¹ (M1 s) (y s)) _ t := h2.mul h2
  have a3 : HasDerivAt (fun s : ℝ => TT k⁻¹ (M s) (z s) * TT k⁻¹ (M s) (z s)) _ t := h3.mul h3
  have h : HasDerivAt (fun s : ℝ => XX k⁻¹ (M s) (M2 s) (x s) * XX k⁻¹ (M s) (M2 s) (x s) +
      YY k⁻¹ (M1 s) (y s) * YY k⁻¹ (M1 s) (y s) +
      TT k⁻¹ (M s) (z s) * TT k⁻¹ (M s) (z s) / 4) _ t := (a1.add a2).add (a3.div_const 4)
  refine h.congr_deriv ?_
  ring

theorem size_continuous (S : ModeSol k e M M1 M2 M3 x y z) :
    ContinuousOn (fun s : ℝ => size (XX k⁻¹ (M s) (M2 s) (x s)) (YY k⁻¹ (M1 s) (y s))
      (TT k⁻¹ (M s) (z s))) (Icc 0 e) := by
  have c2 : ContinuousOn (fun s : ℝ => M s * M s) (Icc 0 e) := S.cM.mul S.cM
  have c3 : ContinuousOn (fun s : ℝ => M s * M s * M s) (Icc 0 e) := c2.mul S.cM
  have c4 : ContinuousOn (fun s : ℝ => M2 s / 4 + M s * M s * M s / 2) (Icc 0 e) :=
    (S.cM2.div_const 4).add (c3.div_const 2)
  have cX : ContinuousOn (fun s : ℝ => XX k⁻¹ (M s) (M2 s) (x s)) (Icc 0 e) :=
    (S.cx.add (S.cM.mul continuousOn_const)).sub (c4.mul continuousOn_const)
  have cY : ContinuousOn (fun s : ℝ => YY k⁻¹ (M1 s) (y s)) (Icc 0 e) :=
    S.cy.sub ((S.cM1.mul continuousOn_const).div_const 2)
  have cT : ContinuousOn (fun s : ℝ => TT k⁻¹ (M s) (z s)) (Icc 0 e) :=
    (continuousOn_const.mul (continuousOn_const.add S.cz)).sub (c2.mul continuousOn_const)
  exact ((cX.mul cX).add (cY.mul cY)).add ((cT.mul cT).div_const 4)

/-- The deviation is of third order in the inverse momentum, uniformly up to the bang. -/
theorem deviation_bound (S : ModeSol k e M M1 M2 M3 x y z) {P : ℝ} (hP : 0 ≤ P)
    (hp : ∀ t ∈ Ioo 0 e, |drive (M t) (M1 t) (M3 t)| ≤ P) {t : ℝ} (ht : t ∈ Icc 0 e) :
    Real.sqrt (size (XX k⁻¹ (M t) (M2 t) (x t)) (YY k⁻¹ (M1 t) (y t)) (TT k⁻¹ (M t) (z t))) ≤
      Real.sqrt (size (XX k⁻¹ (M 0) (M2 0) (x 0)) (YY k⁻¹ (M1 0) (y 0)) (TT k⁻¹ (M 0) (z 0))) +
        P * (k⁻¹ * k⁻¹ * k⁻¹) * t := by
  have hq : 0 < k⁻¹ := inv_pos.2 S.kpos
  have hq3 : 0 ≤ k⁻¹ * k⁻¹ * k⁻¹ := (mul_pos (mul_pos hq hq) hq).le
  refine growth (N := fun s : ℝ => size (XX k⁻¹ (M s) (M2 s) (x s)) (YY k⁻¹ (M1 s) (y s))
    (TT k⁻¹ (M s) (z s))) (mul_nonneg hP hq3) (size_continuous S) (fun s hs => d_size S hs)
    (fun s _ => size_nonneg _ _ _) (fun s hs => ?_) ht

  have h1 := (size_abs (XX k⁻¹ (M s) (M2 s) (x s)) (YY k⁻¹ (M1 s) (y s)) (TT k⁻¹ (M s) (z s))).1
  have h2 : |drive (M s) (M1 s) (M3 s) * (k⁻¹ * k⁻¹ * k⁻¹)| ≤ P * (k⁻¹ * k⁻¹ * k⁻¹) := by
    rw [abs_mul, abs_of_nonneg hq3]
    exact mul_le_mul_of_nonneg_right (hp s hs) hq3
  have h3 := mul_le_mul h1 h2 (abs_nonneg _) (Real.sqrt_nonneg _)
  rw [← abs_mul] at h3
  have h4 := neg_abs_le (XX k⁻¹ (M s) (M2 s) (x s) *
    (drive (M s) (M1 s) (M3 s) * (k⁻¹ * k⁻¹ * k⁻¹)))
  linarith

/-- The Bloch vector stays on the unit sphere. -/
theorem sphere_all (S : ModeSol k e M M1 M2 M3 x y z) {t : ℝ} (ht : t ∈ Icc 0 e) :
    x t * x t + y t * y t + z t * z t = 1 := by
  have hd : ∀ s ∈ Ioo 0 e,
      HasDerivAt (fun r : ℝ => x r * x r + y r * y r + z r * z r) 0 s := by
    intro s hs
    have a1 : HasDerivAt (fun r : ℝ => x r * x r) _ s := (S.dx s hs).mul (S.dx s hs)
    have a2 : HasDerivAt (fun r : ℝ => y r * y r) _ s := (S.dy s hs).mul (S.dy s hs)
    have a3 : HasDerivAt (fun r : ℝ => z r * z r) _ s := (S.dz s hs).mul (S.dz s hs)
    have h : HasDerivAt (fun r : ℝ => x r * x r + y r * y r + z r * z r) _ s := (a1.add a2).add a3
    refine h.congr_deriv ?_
    ring
  have hc : ContinuousOn (fun r : ℝ => x r * x r + y r * y r + z r * z r) (Icc 0 e) :=
    ((S.cx.mul S.cx).add (S.cy.mul S.cy)).add (S.cz.mul S.cz)
  have hdiff : DifferentiableOn ℝ (fun r : ℝ => x r * x r + y r * y r + z r * z r)
      (interior (Icc 0 e)) := by
    rw [interior_Icc]
    exact fun s hs => (hd s hs).differentiableAt.differentiableWithinAt
  have h1 : ∀ s ∈ interior (Icc 0 e),
      deriv (fun r : ℝ => x r * x r + y r * y r + z r * z r) s ≤ 0 := by
    rw [interior_Icc]
    exact fun s hs => (hd s hs).deriv.le
  have h2 : ∀ s ∈ interior (Icc 0 e),
      0 ≤ deriv (fun r : ℝ => x r * x r + y r * y r + z r * z r) s := by
    rw [interior_Icc]
    exact fun s hs => (hd s hs).deriv.ge
  have z0 : (0 : ℝ) ∈ Icc 0 e := ⟨le_refl _, ht.1.trans ht.2⟩
  have u1 := antitoneOn_of_deriv_nonpos (convex_Icc 0 e) hc hdiff h1 z0 ht ht.1
  have u2 := monotoneOn_of_deriv_nonneg (convex_Icc 0 e) hc hdiff h2 z0 ht ht.1
  have u3 : x t * x t + y t * y t + z t * z t ≤ x 0 * x 0 + y 0 * y 0 + z 0 * z 0 := u1
  have u4 : x 0 * x 0 + y 0 * y 0 + z 0 * z 0 ≤ x t * x t + y t * y t + z t * z t := u2
  exact (le_antisymm u3 u4).trans S.sphere

end Mode

/-! ### The energy that remains after the subtraction -/

/-- Energy of one mode minus its vacuum value up to third order in the inverse momentum. -/
noncomputable def rest (k M M1 x z : ℝ) : ℝ :=
  k * z + M * x + k + M ^ 2 * k⁻¹ / 2 - (M1 ^ 2 + M ^ 4) * k⁻¹ ^ 3 / 8

/-- **Completing the square.** On the unit sphere the remaining energy is a quadratic expression in
the deviations. -/
theorem rest_square {k M M1 M2 x y z : ℝ} (hk : k ≠ 0) (hs : x * x + y * y + z * z = 1) :
    rest k M M1 x z = k / 2 * ((XX k⁻¹ M M2 x + third M M2 * (k⁻¹ * k⁻¹ * k⁻¹)) ^ 2 +
      YY k⁻¹ M1 y ^ 2 + TT k⁻¹ M z ^ 2 / 4 +
      k⁻¹ ^ 2 * (M1 * YY k⁻¹ M1 y + M ^ 2 * TT k⁻¹ M z / 2)) := by
  have hq : k * k⁻¹ = 1 := mul_inv_cancel₀ hk
  unfold rest XX YY TT third
  linear_combination (-k / 2) * hs +
    ((M ^ 4 * k⁻¹ ^ 3 - 4 * M ^ 2 * k⁻¹ - 8 * M * x + M1 ^ 2 * k⁻¹ ^ 3) / 8) * hq

theorem rest_estimate {k X Y T a3 M M1 K A c : ℝ} (hk : 0 < k) (hc : 0 ≤ c) (_hA : 0 ≤ A)
    (hK : 0 ≤ K) (hX : |X| ≤ c * k⁻¹ ^ 3) (hY : |Y| ≤ c * k⁻¹ ^ 3) (hT : |T| ≤ 2 * (c * k⁻¹ ^ 3))
    (ha : |a3| ≤ A * k⁻¹ ^ 3) (hM : |M| ≤ K) (hM1 : |M1| ≤ K) :
    |k / 2 * ((X + a3) ^ 2 + Y ^ 2 + T ^ 2 / 4 + k⁻¹ ^ 2 * (M1 * Y + M ^ 2 * T / 2))| ≤
      (2 * c ^ 2 + A ^ 2) * k⁻¹ ^ 5 + (K + K ^ 2) * c * k⁻¹ ^ 4 := by
  have hq : k * k⁻¹ = 1 := mul_inv_cancel₀ hk.ne'
  have hq0 : 0 < k⁻¹ := inv_pos.2 hk
  have q3 : 0 ≤ k⁻¹ ^ 3 := (pow_pos hq0 3).le
  have s1 : X ^ 2 ≤ (c * k⁻¹ ^ 3) ^ 2 := sq_le_sq.2 (hX.trans (le_abs_self _))
  have s2 : Y ^ 2 ≤ (c * k⁻¹ ^ 3) ^ 2 := sq_le_sq.2 (hY.trans (le_abs_self _))
  have s3 : T ^ 2 ≤ (2 * (c * k⁻¹ ^ 3)) ^ 2 := sq_le_sq.2 (hT.trans (le_abs_self _))
  have s4 : a3 ^ 2 ≤ (A * k⁻¹ ^ 3) ^ 2 := sq_le_sq.2 (ha.trans (le_abs_self _))
  have s5 : (X + a3) ^ 2 ≤ 2 * X ^ 2 + 2 * a3 ^ 2 := by
    have h := sq_nonneg (X - a3)
    linarith
  have m1 : |M1 * Y| ≤ K * (c * k⁻¹ ^ 3) := by
    rw [abs_mul]
    exact mul_le_mul hM1 hY (abs_nonneg _) hK
  have m0 : M ^ 2 ≤ K ^ 2 := sq_le_sq.2 (hM.trans (le_abs_self _))
  have m2 : |M ^ 2 * T / 2| ≤ K ^ 2 * (c * k⁻¹ ^ 3) := by
    have e : M ^ 2 * T / 2 = M ^ 2 * (T / 2) := by ring
    have h : |T / 2| ≤ c * k⁻¹ ^ 3 := by
      rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
      linarith
    rw [e, abs_mul, abs_of_nonneg (sq_nonneg M)]
    exact mul_le_mul m0 h (abs_nonneg _) (sq_nonneg K)
  have m3 : |M1 * Y + M ^ 2 * T / 2| ≤ (K + K ^ 2) * (c * k⁻¹ ^ 3) := by
    refine (abs_add_le _ _).trans ?_
    linarith
  have m4 : |k⁻¹ ^ 2 * (M1 * Y + M ^ 2 * T / 2)| ≤ k⁻¹ ^ 2 * ((K + K ^ 2) * (c * k⁻¹ ^ 3)) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg k⁻¹)]
    exact mul_le_mul_of_nonneg_left m3 (sq_nonneg k⁻¹)
  have p0 : 0 ≤ (X + a3) ^ 2 + Y ^ 2 + T ^ 2 / 4 := by
    have h1 := sq_nonneg (X + a3)
    have h2 := sq_nonneg Y
    have h3 := sq_nonneg T
    linarith
  have tot : |(X + a3) ^ 2 + Y ^ 2 + T ^ 2 / 4 + k⁻¹ ^ 2 * (M1 * Y + M ^ 2 * T / 2)| ≤
      (4 * c ^ 2 + 2 * A ^ 2) * k⁻¹ ^ 6 + (K + K ^ 2) * c * k⁻¹ ^ 5 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg p0]
    have e1 : (c * k⁻¹ ^ 3) ^ 2 = c ^ 2 * k⁻¹ ^ 6 := by ring
    have e2 : (2 * (c * k⁻¹ ^ 3)) ^ 2 = 4 * (c ^ 2 * k⁻¹ ^ 6) := by ring
    have e3 : (A * k⁻¹ ^ 3) ^ 2 = A ^ 2 * k⁻¹ ^ 6 := by ring
    have e4 : k⁻¹ ^ 2 * ((K + K ^ 2) * (c * k⁻¹ ^ 3)) = (K + K ^ 2) * c * k⁻¹ ^ 5 := by ring
    rw [e1] at s1 s2
    rw [e2] at s3
    rw [e3] at s4
    rw [e4] at m4
    have e5 : (4 * c ^ 2 + 2 * A ^ 2) * k⁻¹ ^ 6 =
        4 * (c ^ 2 * k⁻¹ ^ 6) + 2 * (A ^ 2 * k⁻¹ ^ 6) := by ring
    rw [e5]
    linarith
  have hk2 : 0 ≤ k / 2 := by linarith
  rw [abs_mul, abs_of_nonneg hk2]
  refine (mul_le_mul_of_nonneg_left tot hk2).trans ?_
  have f1 : k / 2 * ((4 * c ^ 2 + 2 * A ^ 2) * k⁻¹ ^ 6 + (K + K ^ 2) * c * k⁻¹ ^ 5) =
      (2 * c ^ 2 + A ^ 2) * k⁻¹ ^ 5 + (K + K ^ 2) * c * k⁻¹ ^ 4 / 2 := by
    linear_combination ((2 * c ^ 2 + A ^ 2) * k⁻¹ ^ 5 + (K + K ^ 2) * c * k⁻¹ ^ 4 / 2) * hq
  have f2 : 0 ≤ (K + K ^ 2) * c * k⁻¹ ^ 4 :=
    mul_nonneg (mul_nonneg (add_nonneg hK (sq_nonneg K)) hc) (pow_pos hq0 4).le
  rw [f1]
  linarith

theorem third_le {M M2 K : ℝ} (hM : |M| ≤ K) (hM2 : |M2| ≤ K) :
    |third M M2| ≤ K + K ^ 3 := by
  have hK : 0 ≤ K := (abs_nonneg M).trans hM
  have h1 : |M * M * M| ≤ K ^ 3 := by
    rw [abs_mul, abs_mul]
    have h := mul_le_mul (mul_le_mul hM hM (abs_nonneg _) hK) hM (abs_nonneg _)
      (mul_nonneg hK hK)
    linarith
  have h2 := abs_le.1 h1
  have h3 := abs_le.1 hM2
  unfold third
  rw [abs_le]
  have h4 : 0 ≤ K ^ 3 := pow_nonneg hK 3
  constructor
  · linarith [h2.1, h3.1]
  · linarith [h2.2, h3.2]

theorem drive_le {M M1 M3 K : ℝ} (hM : |M| ≤ K) (hM1 : |M1| ≤ K) (hM3 : |M3| ≤ K) :
    |drive M M1 M3| ≤ K + 2 * K ^ 3 := by
  have hK : 0 ≤ K := (abs_nonneg M).trans hM
  have h1 : |M * M * M1| ≤ K ^ 3 := by
    rw [abs_mul, abs_mul]
    have h := mul_le_mul (mul_le_mul hM hM (abs_nonneg _) hK) hM1 (abs_nonneg _)
      (mul_nonneg hK hK)
    linarith
  have h2 := abs_le.1 h1
  have h3 := abs_le.1 hM3
  unfold drive
  rw [abs_le]
  have h4 : 0 ≤ K ^ 3 := pow_nonneg hK 3
  constructor
  · linarith [h2.1, h3.1]
  · linarith [h2.2, h3.2]

/-- Constant in front of the bound for one mode. It does not depend on the momentum. -/
noncomputable def modeConst (K c0 e : ℝ) : ℝ :=
  2 * (c0 + (K + 2 * K ^ 3) * e) ^ 2 + (K + K ^ 3) ^ 2 +
    (K + K ^ 2) * (c0 + (K + 2 * K ^ 3) * e)

/-- **One mode, uniformly up to the bang.** If the mass and three derivatives are bounded by K and
the initial state is adiabatic up to third order, then the remaining energy of the mode is at most
a constant times 1/k⁴ + 1/k⁵ on the whole closed interval. The constant does not depend on k. -/
theorem rest_bound {k e K c0 : ℝ} {M M1 M2 M3 x y z : ℝ → ℝ}
    (S : ModeSol k e M M1 M2 M3 x y z) (hc0 : 0 ≤ c0)
    (hM : ∀ t ∈ Icc 0 e, |M t| ≤ K) (hM1 : ∀ t ∈ Icc 0 e, |M1 t| ≤ K)
    (hM2 : ∀ t ∈ Icc 0 e, |M2 t| ≤ K) (hM3 : ∀ t ∈ Icc 0 e, |M3 t| ≤ K)
    (h0 : Real.sqrt (size (XX k⁻¹ (M 0) (M2 0) (x 0)) (YY k⁻¹ (M1 0) (y 0))
      (TT k⁻¹ (M 0) (z 0))) ≤ c0 * k⁻¹ ^ 3) {t : ℝ} (ht : t ∈ Icc 0 e) :
    |rest k (M t) (M1 t) (x t) (z t)| ≤ modeConst K c0 e * (k⁻¹ ^ 4 + k⁻¹ ^ 5) := by
  have hq0 : 0 < k⁻¹ := inv_pos.2 S.kpos
  have hK : 0 ≤ K := (abs_nonneg _).trans (hM t ht)
  have he : 0 ≤ e := ht.1.trans ht.2
  have hP : 0 ≤ K + 2 * K ^ 3 := by
    have h := pow_nonneg hK 3
    linarith
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = c0 + (K + 2 * K ^ 3) * e := ⟨_, rfl⟩
  have hc : 0 ≤ c := by
    rw [hcdef]
    exact add_nonneg hc0 (mul_nonneg hP he)
  have b := deviation_bound S hP (fun s hs =>
    drive_le (hM s ⟨hs.1.le, hs.2.le⟩) (hM1 s ⟨hs.1.le, hs.2.le⟩) (hM3 s ⟨hs.1.le, hs.2.le⟩)) ht
  have q3 : 0 ≤ k⁻¹ ^ 3 := (pow_pos hq0 3).le
  have b2 : Real.sqrt (size (XX k⁻¹ (M t) (M2 t) (x t)) (YY k⁻¹ (M1 t) (y t))
      (TT k⁻¹ (M t) (z t))) ≤ c * k⁻¹ ^ 3 := by
    refine b.trans ?_
    have h1 := mul_le_mul_of_nonneg_left ht.2 (mul_nonneg hP q3)
    have e1 : (K + 2 * K ^ 3) * (k⁻¹ * k⁻¹ * k⁻¹) * t = (K + 2 * K ^ 3) * k⁻¹ ^ 3 * t := by ring
    have e2 : c * k⁻¹ ^ 3 = c0 * k⁻¹ ^ 3 + (K + 2 * K ^ 3) * k⁻¹ ^ 3 * e := by
      rw [hcdef]
      ring
    rw [e1, e2]
    linarith
  obtain ⟨a1, a2, a3⟩ := size_abs (XX k⁻¹ (M t) (M2 t) (x t)) (YY k⁻¹ (M1 t) (y t))
    (TT k⁻¹ (M t) (z t))
  have t3 : |third (M t) (M2 t) * (k⁻¹ * k⁻¹ * k⁻¹)| ≤ (K + K ^ 3) * k⁻¹ ^ 3 := by
    have e1 : k⁻¹ * k⁻¹ * k⁻¹ = k⁻¹ ^ 3 := by ring
    rw [e1, abs_mul, abs_of_nonneg q3]
    exact mul_le_mul_of_nonneg_right (third_le (hM t ht) (hM2 t ht)) q3
  rw [rest_square (M2 := M2 t) S.kpos.ne' (sphere_all S ht)]
  have hA : 0 ≤ K + K ^ 3 := add_nonneg hK (pow_nonneg hK 3)
  refine (rest_estimate S.kpos hc hA hK (a1.trans b2) (a2.trans b2) (a3.trans (by linarith)) t3
    (hM t ht) (hM1 t ht)).trans ?_
  have q4 : 0 ≤ k⁻¹ ^ 4 := (pow_pos hq0 4).le
  have q5 : 0 ≤ k⁻¹ ^ 5 := (pow_pos hq0 5).le
  have n1 : 0 ≤ 2 * c ^ 2 + (K + K ^ 3) ^ 2 := by
    have h1 := sq_nonneg c
    have h2 := sq_nonneg (K + K ^ 3)
    linarith
  have n2 : 0 ≤ (K + K ^ 2) * c := mul_nonneg (add_nonneg hK (sq_nonneg K)) hc
  have w1 := mul_nonneg n1 q4
  have w2 := mul_nonneg n2 q5
  have e3 : modeConst K c0 e * (k⁻¹ ^ 4 + k⁻¹ ^ 5) =
      (2 * c ^ 2 + (K + K ^ 3) ^ 2) * k⁻¹ ^ 4 + (2 * c ^ 2 + (K + K ^ 3) ^ 2) * k⁻¹ ^ 5 +
        ((K + K ^ 2) * c * k⁻¹ ^ 4 + (K + K ^ 2) * c * k⁻¹ ^ 5) := by
    unfold modeConst
    rw [← hcdef]
    ring
  rw [e3]
  linarith

/-- The derivative of the remaining energy: only the first deviation enters. -/
theorem d_rest {k e : ℝ} {M M1 M2 M3 x y z : ℝ → ℝ} (S : ModeSol k e M M1 M2 M3 x y z) {t : ℝ}
    (ht : t ∈ Ioo 0 e) :
    HasDerivAt (fun s : ℝ => rest k (M s) (M1 s) (x s) (z s))
      (M1 t * XX k⁻¹ (M t) (M2 t) (x t)) t := by
  have h1 := S.dM t ht
  have h2 := S.dM1 t ht
  have a1 : HasDerivAt (fun s : ℝ => M s * M s) _ t := h1.mul h1
  have a2 : HasDerivAt (fun s : ℝ => M s * M s * (M s * M s)) _ t := a1.mul a1
  have a3 : HasDerivAt (fun s : ℝ => M1 s * M1 s) _ t := h2.mul h2
  have a4 : HasDerivAt (fun s : ℝ => M s * x s) _ t := h1.mul (S.dx t ht)
  have h : HasDerivAt (fun s : ℝ => k * z s + M s * x s + k + M s * M s * k⁻¹ / 2 -
      (M1 s * M1 s + M s * M s * (M s * M s)) * k⁻¹ ^ 3 / 8) _ t :=
    ((((((S.dz t ht).const_mul k).add a4).add_const k).add ((a1.mul_const k⁻¹).div_const 2)).sub
      (((a3.add a2).mul_const (k⁻¹ ^ 3)).div_const 8))
  have h5 := h.congr_deriv (g' := M1 t * XX k⁻¹ (M t) (M2 t) (x t)) (by
    unfold XX third
    ring)
  have ef : (fun s : ℝ => rest k (M s) (M1 s) (x s) (z s)) =
      fun s : ℝ => k * z s + M s * x s + k + M s * M s * k⁻¹ / 2 -
        (M1 s * M1 s + M s * M s * (M s * M s)) * k⁻¹ ^ 3 / 8 := by
    funext s
    unfold rest
    ring
  rw [ef]
  exact h5

/-! ### The state at the bang -/

/-- **The bang state.** With x = 0 and y = m c / (2 k²) at the bang, where c is the speed of the
scale factor, the deviation at the bang is of order 1/k⁴. This state is symmetric under the
reflection at the bang, unlike the conformal vacuum it has finite energy. -/
theorem bang_state {k c1 : ℝ} (_hk : 0 < k) (hy : (c1 * (k⁻¹ * k⁻¹) / 2) ^ 2 ≤ 1) :
    Real.sqrt (size (XX k⁻¹ 0 0 0) (YY k⁻¹ c1 (c1 * (k⁻¹ * k⁻¹) / 2))
      (TT k⁻¹ 0 (-Real.sqrt (1 - (c1 * (k⁻¹ * k⁻¹) / 2) ^ 2)))) ≤ c1 ^ 2 / 4 * k⁻¹ ^ 4 := by
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = (c1 * (k⁻¹ * k⁻¹) / 2) ^ 2 := ⟨_, rfl⟩
  have p0 : 0 ≤ p := by
    rw [hp]
    exact sq_nonneg _
  rw [← hp] at hy ⊢
  have s0 := Real.sqrt_nonneg (1 - p)
  have s1 := Real.sq_sqrt (show 0 ≤ 1 - p by linarith)
  have s2 : Real.sqrt (1 - p) ≤ 1 := by
    refine Real.sqrt_le_iff.2 ⟨zero_le_one, ?_⟩
    linarith
  have s3 : 1 - Real.sqrt (1 - p) ≤ p := by
    have h := mul_nonneg s0 (sub_nonneg.2 s2)
    have e : Real.sqrt (1 - p) * (1 - Real.sqrt (1 - p)) =
        Real.sqrt (1 - p) - Real.sqrt (1 - p) ^ 2 := by ring
    rw [e, s1] at h
    linarith
  have e1 : size (XX k⁻¹ 0 0 0) (YY k⁻¹ c1 (c1 * (k⁻¹ * k⁻¹) / 2))
      (TT k⁻¹ 0 (-Real.sqrt (1 - p))) = (1 - Real.sqrt (1 - p)) ^ 2 := by
    unfold size XX YY TT third
    ring
  rw [e1, Real.sqrt_sq (sub_nonneg.2 s2)]
  have e2 : c1 ^ 2 / 4 * k⁻¹ ^ 4 = p := by
    rw [hp]
    ring
  rw [e2]
  exact s3

end QBIR81N200ModeRemainder
#print axioms QBIR81N200ModeRemainder.sqrt_shift
#print axioms QBIR81N200ModeRemainder.growth
#print axioms QBIR81N200ModeRemainder.size_nonneg
#print axioms QBIR81N200ModeRemainder.size_abs
#print axioms QBIR81N200ModeRemainder.d_cube
#print axioms QBIR81N200ModeRemainder.d_XX
#print axioms QBIR81N200ModeRemainder.d_YY
#print axioms QBIR81N200ModeRemainder.d_TT
#print axioms QBIR81N200ModeRemainder.d_size
#print axioms QBIR81N200ModeRemainder.size_continuous
#print axioms QBIR81N200ModeRemainder.deviation_bound
#print axioms QBIR81N200ModeRemainder.sphere_all
#print axioms QBIR81N200ModeRemainder.rest_square
#print axioms QBIR81N200ModeRemainder.rest_estimate
#print axioms QBIR81N200ModeRemainder.third_le
#print axioms QBIR81N200ModeRemainder.drive_le
#print axioms QBIR81N200ModeRemainder.rest_bound
#print axioms QBIR81N200ModeRemainder.d_rest
#print axioms QBIR81N200ModeRemainder.bang_state

namespace QBIR81N863ParticleEnergy
open Set Filter MeasureTheory Metric
open scoped Topology
set_option maxHeartbeats 1000000

/-- The energy (times a) of a particle with momentum p.1 and mass p.2 at the scale factor s. -/
noncomputable def ken (s : ℝ) (p : ℝ × ℝ) : ℝ := Real.sqrt (p.1 * p.1 + p.2 * p.2 * (s * s))

/-- The derivative of this energy by the scale factor. -/
noncomputable def kfo (s : ℝ) (p : ℝ × ℝ) : ℝ := p.2 * p.2 * s / ken s p

/-- The energy (times a) of a gas of free particles. -/
noncomputable def Energy (μ : Measure (ℝ × ℝ)) (s : ℝ) : ℝ := ∫ p, ken s p ∂μ

/-- The derivative of the energy. -/
noncomputable def Force (μ : Measure (ℝ × ℝ)) (s : ℝ) : ℝ := ∫ p, kfo s p ∂μ

/-! ### Complex scale factors -/

noncomputable def cw (z : ℂ) (p : ℝ × ℝ) : ℂ := (p.1 : ℂ) * p.1 + (p.2 : ℂ) * p.2 * (z * z)
noncomputable def cen (z : ℂ) (p : ℝ × ℝ) : ℂ := cw z p ^ (1 / 2 : ℂ)
noncomputable def cfo (z : ℂ) (p : ℝ × ℝ) : ℂ := (p.2 : ℂ) * p.2 * z / cen z p

theorem in_disc {s : ℝ} {z : ℂ} (hs : 0 < s) (hz : z ∈ ball (s : ℂ) (s / 4)) :
    s * s / 2 ≤ z.re * z.re - z.im * z.im ∧ ‖z‖ ≤ 5 / 4 * s := by
  have d : ‖z - s‖ < s / 4 := by
    have k := mem_ball.1 hz
    rw [dist_eq_norm] at k
    exact k
  have r1 := (Complex.abs_re_le_norm (z - s)).trans d.le
  have i1 := (Complex.abs_im_le_norm (z - s)).trans d.le
  rw [Complex.sub_re, Complex.ofReal_re] at r1
  rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at i1
  obtain ⟨r2, r3⟩ := abs_le.1 r1
  obtain ⟨i2, i3⟩ := abs_le.1 i1
  refine ⟨?_, ?_⟩
  · have k1 : 3 / 4 * s * (3 / 4 * s) ≤ z.re * z.re :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    have k2 : 0 ≤ (s / 4 - z.im) * (s / 4 + z.im) := mul_nonneg (by linarith) (by linarith)
    linarith
  · have k := norm_add_le (z - s) (s : ℂ)
    rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs] at k
    linarith

theorem cw_re (z : ℂ) (p : ℝ × ℝ) :
    (cw z p).re = p.1 * p.1 + p.2 * p.2 * (z.re * z.re - z.im * z.im) := by
  have e : cw z p = ((p.1 * p.1 : ℝ) : ℂ) + ((p.2 * p.2 : ℝ) : ℂ) * (z * z) := by
    unfold cw
    push_cast
    ring
  rw [e, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.mul_re]

theorem cw_low {s : ℝ} {z : ℂ} (hs : 0 < s) (hz : z ∈ ball (s : ℂ) (s / 4)) (p : ℝ × ℝ) :
    p.2 * p.2 * (s * s / 2) ≤ (cw z p).re := by
  rw [cw_re]
  have k := mul_le_mul_of_nonneg_left (in_disc hs hz).1 (mul_self_nonneg p.2)
  linarith [mul_self_nonneg p.1]

theorem cen_sq (z : ℂ) (p : ℝ × ℝ) : cen z p * cen z p = cw z p := by
  unfold cen
  by_cases h : cw z p = 0
  · rw [h, Complex.zero_cpow (by norm_num), mul_zero]
  · rw [← Complex.cpow_add _ _ h, add_halves, Complex.cpow_one]

theorem cw_deriv (z : ℂ) (p : ℝ × ℝ) :
    HasDerivAt (fun z => cw z p) ((p.2 : ℂ) * p.2 * (2 * z)) z := by
  have k := (((hasDerivAt_id' z).fun_mul (hasDerivAt_id' z)).const_mul
    ((p.2 : ℂ) * p.2)).const_add ((p.1 : ℂ) * p.1)
  refine k.congr_deriv ?_
  ring

/-- The energy of one particle is holomorphic near every positive scale factor. -/
theorem cen_deriv {s : ℝ} {z : ℂ} (hs : 0 < s) (hz : z ∈ ball (s : ℂ) (s / 4)) (p : ℝ × ℝ) :
    HasDerivAt (fun z => cen z p) (cfo z p) z := by
  by_cases m : p.2 = 0
  · have e : (fun z => cen z p) = fun _ => ((p.1 : ℂ) * p.1) ^ (1 / 2 : ℂ) := by
      funext v
      have q : cw v p = (p.1 : ℂ) * p.1 := by
        unfold cw
        rw [m, Complex.ofReal_zero]
        ring
      unfold cen
      rw [q]
    have f : cfo z p = 0 := by
      unfold cfo
      rw [m, Complex.ofReal_zero, zero_mul, zero_mul, zero_div]
    rw [e, f]
    exact hasDerivAt_const z _
  · have pos : 0 < (cw z p).re := by
      have k1 : 0 < p.2 * p.2 := mul_self_pos.2 m
      have k2 : 0 < p.2 * p.2 * (s * s / 2) := mul_pos k1 (half_pos (mul_pos hs hs))
      exact k2.trans_le (cw_low hs hz p)
    have ne : cw z p ≠ 0 := fun h => by
      rw [h, Complex.zero_re] at pos
      exact lt_irrefl _ pos
    have g0 : cen z p ≠ 0 := fun h => by
      have k := cen_sq z p
      rw [h, mul_zero] at k
      exact ne k.symm
    have k := (cw_deriv z p).cpow_const (c := (1 / 2 : ℂ))
      (Complex.mem_slitPlane_iff.2 (Or.inl pos))
    refine k.congr_deriv ?_

    rw [Complex.cpow_sub _ _ ne, Complex.cpow_one]
    change 1 / 2 * (cen z p / cw z p) * ((p.2 : ℂ) * p.2 * (2 * z)) = cfo z p
    unfold cfo
    rw [← cen_sq z p]
    generalize cen z p = g at g0 ⊢
    field_simp


/-- The derivative is at most 2 m. -/
theorem cfo_le {s : ℝ} {z : ℂ} (hs : 0 < s) (hz : z ∈ ball (s : ℂ) (s / 4)) (p : ℝ × ℝ) :
    ‖cfo z p‖ ≤ 2 * |p.2| := by
  by_cases m : p.2 = 0
  · unfold cfo
    rw [m, Complex.ofReal_zero, zero_mul, zero_mul, zero_div, norm_zero, abs_zero, mul_zero]
  · obtain ⟨G, hG⟩ : ∃ G : ℝ, G = ‖cen z p‖ := ⟨_, rfl⟩
    obtain ⟨r, hr⟩ : ∃ r : ℝ, r = ‖z‖ := ⟨_, rfl⟩
    have G0 : 0 ≤ G := by
      rw [hG]
      exact norm_nonneg _
    have r0 : 0 ≤ r := by
      rw [hr]
      exact norm_nonneg _
    have mm : 0 < p.2 * p.2 := mul_self_pos.2 m
    have GG : p.2 * p.2 * (s * s / 2) ≤ G * G := by
      rw [hG, ← norm_mul, cen_sq]
      exact (cw_low hs hz p).trans (Complex.re_le_norm _)
    have Gp : 0 < G := by
      rcases G0.eq_or_lt with h | h
      · rw [← h, mul_zero] at GG
        have k2 : 0 < p.2 * p.2 * (s * s / 2) := mul_pos mm (half_pos (mul_pos hs hs))
        exact absurd GG (not_le.2 k2)
      · exact h
    have rr : r * r ≤ 2 * (s * s) := by
      have k := (in_disc hs hz).2
      rw [← hr] at k
      have k2 := mul_le_mul k k r0 (by linarith)
      linarith [mul_pos hs hs]
    unfold cfo
    rw [norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul_abs_self, ← hG,
      ← hr, div_le_iff₀ Gp]
    refine le_of_sq_le_sq ?_ (mul_nonneg (mul_nonneg zero_le_two (abs_nonneg _)) G0)
    have e : (2 * |p.2| * G) ^ 2 = 4 * (p.2 * p.2) * (G * G) := by
      rw [← abs_mul_abs_self p.2]
      ring
    rw [e]
    have a1 := mul_le_mul_of_nonneg_left rr (mul_self_nonneg (p.2 * p.2))
    have a2 := mul_le_mul_of_nonneg_left GG (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) mm.le)
    have a3 : (p.2 * p.2 * r) ^ 2 = p.2 * p.2 * (p.2 * p.2) * (r * r) := by ring
    rw [a3]
    refine a1.trans (le_trans (le_of_eq ?_) a2)
    ring

/-! ### Real values -/

theorem ken_nonneg (s : ℝ) (p : ℝ × ℝ) : 0 ≤ ken s p := Real.sqrt_nonneg _

theorem inside_nonneg (s : ℝ) (p : ℝ × ℝ) : 0 ≤ p.1 * p.1 + p.2 * p.2 * (s * s) :=
  add_nonneg (mul_self_nonneg _) (mul_nonneg (mul_self_nonneg _) (mul_self_nonneg _))

theorem mass_le (p : ℝ × ℝ) : |p.2| ≤ ken 1 p := by
  unfold ken
  refine Real.abs_le_sqrt ?_
  rw [pow_two]
  linarith [mul_self_nonneg p.1]

theorem cen_real (s : ℝ) (p : ℝ × ℝ) : cen (s : ℂ) p = (ken s p : ℂ) := by
  have e : cw (s : ℂ) p = ((p.1 * p.1 + p.2 * p.2 * (s * s) : ℝ) : ℂ) := by
    unfold cw
    push_cast
    ring
  have h : (((1 / 2 : ℝ)) : ℂ) = (1 / 2 : ℂ) := by norm_num
  unfold cen ken
  rw [e, Real.sqrt_eq_rpow, Complex.ofReal_cpow (inside_nonneg s p), h]

theorem cfo_real (s : ℝ) (p : ℝ × ℝ) : cfo (s : ℂ) p = (kfo s p : ℂ) := by
  unfold cfo kfo
  rw [cen_real]
  push_cast
  ring

/-- For a gas of finite energy the particles have finite energy at every complex scale factor. -/
theorem cen_le (z : ℂ) (p : ℝ × ℝ) : ‖cen z p‖ ≤ (1 + ‖z‖) * ken 1 p := by
  have r0 := norm_nonneg z
  refine le_of_sq_le_sq ?_ (mul_nonneg (by linarith) (ken_nonneg 1 p))
  have k1 : ‖cen z p‖ ^ 2 = ‖cw z p‖ := by rw [pow_two, ← norm_mul, cen_sq]
  have k2 : ‖cw z p‖ ≤ p.1 * p.1 + p.2 * p.2 * (‖z‖ * ‖z‖) := by
    unfold cw
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_mul_abs_self, abs_mul_abs_self]
  have k3 : ((1 + ‖z‖) * ken 1 p) ^ 2 = (1 + ‖z‖) ^ 2 * (p.1 * p.1 + p.2 * p.2 * (1 * 1)) := by
    rw [mul_pow]
    unfold ken
    rw [Real.sq_sqrt (inside_nonneg 1 p)]
  rw [k1, k3]
  refine k2.trans ?_
  have k4 := mul_nonneg r0 (mul_self_nonneg p.1)
  have k5 := mul_nonneg r0 (mul_self_nonneg p.2)
  have k6 := mul_nonneg (mul_self_nonneg ‖z‖) (mul_self_nonneg p.1)
  have k7 : (1 + ‖z‖) ^ 2 * (p.1 * p.1 + p.2 * p.2 * (1 * 1)) = p.1 * p.1 +
      p.2 * p.2 * (‖z‖ * ‖z‖) + (2 * (‖z‖ * (p.1 * p.1)) + 2 * (‖z‖ * (p.2 * p.2)) +
      ‖z‖ * ‖z‖ * (p.1 * p.1) + p.2 * p.2) := by ring
  rw [k7]
  linarith [mul_self_nonneg p.2]

theorem cw_cont (z : ℂ) : Continuous fun p : ℝ × ℝ => cw z p := by
  have c1 : Continuous fun p : ℝ × ℝ => (p.1 : ℂ) := Complex.continuous_ofReal.comp continuous_fst
  have c2 : Continuous fun p : ℝ × ℝ => (p.2 : ℂ) := Complex.continuous_ofReal.comp continuous_snd
  exact (c1.mul c1).add ((c2.mul c2).mul continuous_const)

theorem cen_meas (z : ℂ) : Measurable fun p : ℝ × ℝ => cen z p :=
  (cw_cont z).measurable.pow_const (1 / 2 : ℂ)

theorem cfo_meas (z : ℂ) : Measurable fun p : ℝ × ℝ => cfo z p := by
  have c2 : Continuous fun p : ℝ × ℝ => (p.2 : ℂ) := Complex.continuous_ofReal.comp continuous_snd
  exact ((c2.mul c2).mul continuous_const).measurable.div (cen_meas z)

theorem ken_meas (s : ℝ) : Measurable fun p : ℝ × ℝ => ken s p := by
  have c1 : Continuous fun p : ℝ × ℝ => p.1 * p.1 + p.2 * p.2 * (s * s) :=
    (continuous_fst.mul continuous_fst).add ((continuous_snd.mul continuous_snd).mul
      continuous_const)
  exact (Real.continuous_sqrt.comp c1).measurable

theorem kfo_meas (s : ℝ) : Measurable fun p : ℝ × ℝ => kfo s p := by
  have c1 : Continuous fun p : ℝ × ℝ => p.2 * p.2 * s :=
    (continuous_snd.mul continuous_snd).mul continuous_const
  exact c1.measurable.div (ken_meas s)

variable {μ : Measure (ℝ × ℝ)}

/-- **The energy of the gas is holomorphic** near every positive scale factor. -/
theorem energy_holo (fin : Integrable (fun p => ken 1 p) μ) {s : ℝ} {z : ℂ} (hs : 0 < s)
    (hz : z ∈ ball (s : ℂ) (s / 4)) :
    HasDerivAt (fun z => ∫ p, cen z p ∂μ) (∫ p, cfo z p ∂μ) z := by
  have int : Integrable (fun p => cen z p) μ :=
    Integrable.mono' (fin.const_mul (1 + ‖z‖)) (cen_meas z).aestronglyMeasurable
      (Eventually.of_forall fun p => cen_le z p)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := fun z p => cen z p)
    (F' := fun z p => cfo z p) (x₀ := z) (s := ball (s : ℂ) (s / 4))
    (bound := fun p => 2 * ken 1 p) (isOpen_ball.mem_nhds hz)
    (Eventually.of_forall fun v => (cen_meas v).aestronglyMeasurable) int
    (cfo_meas z).aestronglyMeasurable
    (Eventually.of_forall fun p v hv => (cfo_le hs hv p).trans
      (mul_le_mul_of_nonneg_left (mass_le p) zero_le_two))
    (fin.const_mul 2) (Eventually.of_forall fun p v hv => cen_deriv hs hv p)).2

/-- The derivative of the energy, for complex scale factors. -/
noncomputable def forceC (μ : Measure (ℝ × ℝ)) (z : ℂ) : ℂ := ∫ p, cfo z p ∂μ

theorem force_real (s : ℝ) : forceC μ (s : ℂ) = (Force μ s : ℂ) := by
  have e : (fun p => cfo (s : ℂ) p) = fun p => (kfo s p : ℂ) := funext fun p => cfo_real s p
  unfold forceC Force
  rw [e]
  exact integral_complex_ofReal

theorem energy_real (s : ℝ) : ∫ p, cen (s : ℂ) p ∂μ = (Energy μ s : ℂ) := by
  have e : (fun p => cen (s : ℂ) p) = fun p => (ken s p : ℂ) := funext fun p => cen_real s p
  unfold Energy
  rw [e]
  exact integral_complex_ofReal

/-- **The derivative of the energy is analytic** at every positive scale factor. -/
theorem force_analytic (fin : Integrable (fun p => ken 1 p) μ) {s : ℝ} (hs : 0 < s) :
    AnalyticAt ℂ (forceC μ) (s : ℂ) := by
  have q : 0 < s / 4 := by linarith
  have an : AnalyticAt ℂ (fun z => ∫ p, cen z p ∂μ) (s : ℂ) :=
    DifferentiableOn.analyticAt (s := ball (s : ℂ) (s / 4))
      (fun z hz => (energy_holo fin hs hz).differentiableAt.differentiableWithinAt)
      (ball_mem_nhds _ q)
  refine an.deriv.congr ?_
  filter_upwards [ball_mem_nhds (s : ℂ) q] with z hz
  exact (energy_holo fin hs hz).deriv

/-- **The derivative of the energy** by the scale factor. -/
theorem energy_slope (fin : Integrable (fun p => ken 1 p) μ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (Energy μ) (Force μ s) s := by
  have q : 0 < s / 4 := by linarith
  have k := (energy_holo fin hs (mem_ball_self q)).real_of_complex
  have e1 : (∫ p, cfo (s : ℂ) p ∂μ).re = Force μ s := by
    have k1 := force_real (μ := μ) s
    unfold forceC at k1
    rw [k1, Complex.ofReal_re]
  have e2 : (fun x : ℝ => (∫ p, cen (x : ℂ) p ∂μ).re) = Energy μ := funext fun x => by
    rw [energy_real x, Complex.ofReal_re]
  rw [e1, e2] at k
  exact k

end QBIR81N863ParticleEnergy
#print axioms QBIR81N863ParticleEnergy.in_disc
#print axioms QBIR81N863ParticleEnergy.cw_re
#print axioms QBIR81N863ParticleEnergy.cw_low
#print axioms QBIR81N863ParticleEnergy.cen_sq
#print axioms QBIR81N863ParticleEnergy.cw_deriv
#print axioms QBIR81N863ParticleEnergy.cen_deriv
#print axioms QBIR81N863ParticleEnergy.cfo_le
#print axioms QBIR81N863ParticleEnergy.ken_nonneg
#print axioms QBIR81N863ParticleEnergy.inside_nonneg
#print axioms QBIR81N863ParticleEnergy.mass_le
#print axioms QBIR81N863ParticleEnergy.cen_real
#print axioms QBIR81N863ParticleEnergy.cfo_real
#print axioms QBIR81N863ParticleEnergy.cen_le
#print axioms QBIR81N863ParticleEnergy.cw_cont
#print axioms QBIR81N863ParticleEnergy.cen_meas
#print axioms QBIR81N863ParticleEnergy.cfo_meas
#print axioms QBIR81N863ParticleEnergy.ken_meas
#print axioms QBIR81N863ParticleEnergy.kfo_meas
#print axioms QBIR81N863ParticleEnergy.energy_holo
#print axioms QBIR81N863ParticleEnergy.force_real
#print axioms QBIR81N863ParticleEnergy.energy_real
#print axioms QBIR81N863ParticleEnergy.force_analytic
#print axioms QBIR81N863ParticleEnergy.energy_slope

namespace QBIR81N314ModeFrame
open Set
open scoped Topology
set_option maxHeartbeats 1000000

/-! ### A Dirac mode in the frame of its slow vacuum

Time runs backwards: the scale factor a falls with the rate h, a' = -h. The slow vacuum is built
with a smooth rate v (a function of a with derivatives va, vaa), not with the true rate h. So no
derivative of h appears anywhere. -/

/-- Frequency. -/
noncomputable def wf (k M : ℝ) : ℝ := Real.sqrt (k * k + M * M)
/-- Component of the state along the instantaneous vacuum axis. -/
noncomputable def alo (k M x z : ℝ) : ℝ := (M * x + k * z) / wf k M
/-- Component of the state in the plane of the axis, perpendicular to it. -/
noncomputable def per (k M x z : ℝ) : ℝ := (k * x - M * z) / wf k M
/-- First order of the slow vacuum. -/
noncomputable def fir (k m v M : ℝ) : ℝ := -(k * m * v / (2 * wf k M ^ 3))
noncomputable def qu (k m v va M : ℝ) : ℝ :=
  k * m * (va * wf k M ^ 2 - 3 * M * m * v) / (4 * wf k M ^ 6)
/-- Second order of the slow vacuum. -/
noncomputable def sec (k m v va M : ℝ) : ℝ := v * qu k m v va M
/-- Derivative of the second order with respect to a. -/
noncomputable def secD (k m v va vaa M : ℝ) : ℝ :=
  va * qu k m v va M + v * (k * m * (vaa / (4 * wf k M ^ 4) - va * M * m / wf k M ^ 6 -
    3 * m * (m * v + M * va) / (4 * wf k M ^ 6) + 9 * M ^ 2 * m ^ 2 * v / (2 * wf k M ^ 8)))
/-- Squared distance from the slow vacuum. -/
noncomputable def dist2 (k m v va M x y z : ℝ) : ℝ :=
  (per k M x z - sec k m v va M) ^ 2 + (y - fir k m v M) ^ 2 + (1 + alo k M x z) ^ 2
/-- Energy of the mode above the slow vacuum. -/
noncomputable def exen (k m v va M x y z : ℝ) : ℝ := wf k M * dist2 k m v va M x y z / 2
/-- The scalar density above the vacuum. -/
noncomputable def sca (k M x z : ℝ) : ℝ := (M * (1 + alo k M x z) + k * per k M x z) / wf k M

theorem wf_pos {k : ℝ} (hk : 0 < k) (M : ℝ) : 0 < wf k M :=
  Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg (mul_pos hk hk) (mul_self_nonneg M))

theorem wf_sq (k M : ℝ) : wf k M ^ 2 = k ^ 2 + M ^ 2 := by
  unfold wf
  rw [Real.sq_sqrt (add_nonneg (mul_self_nonneg k) (mul_self_nonneg M))]
  ring

theorem wf_ge {k M : ℝ} (hk : 0 < k) (_hM : 0 ≤ M) : k ≤ wf k M ∧ M ≤ wf k M := by
  have h := wf_sq k M
  have p := (wf_pos hk M).le
  exact ⟨(le_abs_self _).trans (abs_le_of_sq_le_sq (by linarith [sq_nonneg M]) p),
    (le_abs_self _).trans (abs_le_of_sq_le_sq (by linarith [sq_nonneg k]) p)⟩

/-- The state of a mode under the exact mode equation, on the way back. -/
structure Mover (k m : ℝ) (a h v va vaa x y z : ℝ → ℝ) (t : ℝ) : Prop where
  kpos : 0 < k
  da : HasDerivAt a (-h t) t
  dv : HasDerivAt v (-(h t * va t)) t
  dva : HasDerivAt va (-(h t * vaa t)) t
  dx : HasDerivAt x (-(2 * k * y t)) t
  dy : HasDerivAt y (2 * k * x t - 2 * (m * a t) * z t) t
  dz : HasDerivAt z (2 * (m * a t) * y t) t

section Rates

variable {k m : ℝ} {a h v va vaa x y z : ℝ → ℝ} {t : ℝ}

theorem d_wf (S : Mover k m a h v va vaa x y z t) :
    HasDerivAt (fun s => wf k (m * a s)) (-(m * a t * m * h t / wf k (m * a t))) t := by
  have p : 0 < k * k + m * a t * (m * a t) :=
    add_pos_of_pos_of_nonneg (mul_pos S.kpos S.kpos) (mul_self_nonneg _)
  have dM := S.da.const_mul m
  have d := ((dM.fun_mul dM).const_add (k * k)).sqrt p.ne'
  change HasDerivAt (fun s => Real.sqrt (k * k + m * a s * (m * a s))) _ t
  refine d.congr_deriv ?_

  unfold wf
  ring

/-- Turning rate of the vacuum axis on the way back. -/
noncomputable def turn (k m h M : ℝ) : ℝ := -(k * m * h / wf k M ^ 2)

theorem d_alo (S : Mover k m a h v va vaa x y z t) :
    HasDerivAt (fun s => alo k (m * a s) (x s) (z s))
      (turn k m (h t) (m * a t) * per k (m * a t) (x t) (z t)) t := by
  have p := wf_pos S.kpos (m * a t)
  have q := wf_sq k (m * a t)
  have dM := S.da.const_mul m
  have d := ((dM.fun_mul S.dx).fun_add (S.dz.const_mul k)).fun_div (d_wf S) p.ne'
  change HasDerivAt (fun s => (m * a s * x s + k * z s) / wf k (m * a s)) _ t
  refine d.congr_deriv ?_
  unfold turn per

  obtain ⟨w, hw⟩ : ∃ w, w = wf k (m * a t) := ⟨_, rfl⟩
  rw [← hw] at p q ⊢
  have p' := p.ne'
  rw [← sub_eq_zero]
  have e2 : w ^ 2 - (k ^ 2 + (m * a t) ^ 2) = 0 := sub_eq_zero.2 q
  refine Eq.trans (b := -(m * h t * x t) / w ^ 3 * (w ^ 2 - (k ^ 2 + (m * a t) ^ 2))) ?_
    (by rw [e2, mul_zero])
  field_simp
  ring


theorem d_per (S : Mover k m a h v va vaa x y z t) :
    HasDerivAt (fun s => per k (m * a s) (x s) (z s))
      (-(2 * wf k (m * a t) * y t) -
        turn k m (h t) (m * a t) * alo k (m * a t) (x t) (z t)) t := by
  have p := wf_pos S.kpos (m * a t)
  have q := wf_sq k (m * a t)
  have dM := S.da.const_mul m
  have d := ((S.dx.const_mul k).fun_sub (dM.fun_mul S.dz)).fun_div (d_wf S) p.ne'
  change HasDerivAt (fun s => (k * x s - m * a s * z s) / wf k (m * a s)) _ t
  refine d.congr_deriv ?_
  unfold turn alo

  obtain ⟨w, hw⟩ : ∃ w, w = wf k (m * a t) := ⟨_, rfl⟩
  rw [← hw] at p q ⊢
  have p' := p.ne'
  rw [← sub_eq_zero]
  have e2 : w ^ 2 - (k ^ 2 + (m * a t) ^ 2) = 0 := sub_eq_zero.2 q
  refine Eq.trans (b := (m * h t * z t + 2 * y t * w ^ 2) / w ^ 3 *
    (w ^ 2 - (k ^ 2 + (m * a t) ^ 2))) ?_ (by rw [e2, mul_zero])
  field_simp
  ring


theorem y_rate (S : Mover k m a h v va vaa x y z t) :
    HasDerivAt y (2 * wf k (m * a t) * per k (m * a t) (x t) (z t)) t := by
  have p := (wf_pos S.kpos (m * a t)).ne'
  refine S.dy.congr_deriv ?_
  unfold per
  field_simp


theorem d_fir (S : Mover k m a h v va vaa x y z t) :
    HasDerivAt (fun s => fir k m (v s) (m * a s))
      (2 * wf k (m * a t) * h t * qu k m (v t) (va t) (m * a t)) t := by
  have p := wf_pos S.kpos (m * a t)
  have dw := d_wf S
  have n : 2 * (wf k (m * a t) * wf k (m * a t) * wf k (m * a t)) ≠ 0 := by positivity
  have d := ((S.dv.const_mul (k * m)).fun_div (((dw.fun_mul dw).fun_mul dw).const_mul 2)
    n).fun_neg
  have e1 : (fun s => fir k m (v s) (m * a s)) = fun s => -(k * m * v s /
      (2 * (wf k (m * a s) * wf k (m * a s) * wf k (m * a s)))) := by
    funext s
    unfold fir
    rw [show wf k (m * a s) ^ 3 = wf k (m * a s) * wf k (m * a s) * wf k (m * a s) by ring]
  rw [e1]
  refine d.congr_deriv ?_
  unfold qu

  obtain ⟨w, hw⟩ : ∃ w, w = wf k (m * a t) := ⟨_, rfl⟩
  rw [← hw] at p ⊢
  have p' := p.ne'
  field_simp
  ring


theorem d_sec (S : Mover k m a h v va vaa x y z t) :
    HasDerivAt (fun s => sec k m (v s) (va s) (m * a s))
      (-(h t * secD k m (v t) (va t) (vaa t) (m * a t))) t := by
  have p := wf_pos S.kpos (m * a t)
  have dw := d_wf S
  have dw2 := dw.fun_mul dw
  have dw6 := (dw2.fun_mul dw2).fun_mul dw2
  have dM := S.da.const_mul m
  have n : 4 * (wf k (m * a t) * wf k (m * a t) * (wf k (m * a t) * wf k (m * a t)) *
      (wf k (m * a t) * wf k (m * a t))) ≠ 0 := by positivity
  have num := ((S.dva.fun_mul dw2).fun_sub ((dM.fun_mul S.dv).const_mul (3 * m))).const_mul (k * m)
  have d := S.dv.fun_mul (num.fun_div (dw6.const_mul 4) n)
  have e1 : (fun s => sec k m (v s) (va s) (m * a s)) = fun s => v s * (k * m * (va s *
      (wf k (m * a s) * wf k (m * a s)) - 3 * m * (m * a s * v s)) /
      (4 * (wf k (m * a s) * wf k (m * a s) * (wf k (m * a s) * wf k (m * a s)) *
      (wf k (m * a s) * wf k (m * a s))))) := by
    funext s
    unfold sec qu
    rw [show wf k (m * a s) ^ 2 = wf k (m * a s) * wf k (m * a s) by ring,
      show wf k (m * a s) ^ 6 = wf k (m * a s) * wf k (m * a s) *
        (wf k (m * a s) * wf k (m * a s)) * (wf k (m * a s) * wf k (m * a s)) by ring,
      show 3 * (m * a s) * m * v s = 3 * m * (m * a s * v s) by ring]
  rw [e1]
  refine d.congr_deriv ?_
  unfold secD qu

  obtain ⟨w, hw⟩ : ∃ w, w = wf k (m * a t) := ⟨_, rfl⟩
  rw [← hw] at p ⊢
  have p' := p.ne'
  field_simp
  ring


/-- **The energy above the slow vacuum.** The derivative of h does not occur. -/
theorem d_exen (S : Mover k m a h v va vaa x y z t) :
    HasDerivAt (fun s => exen k m (v s) (va s) (m * a s) (x s) (y s) (z s))
      (-(m * a t * m * h t / wf k (m * a t)) / 2 *
          dist2 k m (v t) (va t) (m * a t) (x t) (y t) (z t) +
        wf k (m * a t) * (per k (m * a t) (x t) (z t) - sec k m (v t) (va t) (m * a t)) *
          (h t * secD k m (v t) (va t) (vaa t) (m * a t) -
            k * m * (h t - v t) / wf k (m * a t) ^ 2) -
        2 * wf k (m * a t) ^ 2 * qu k m (v t) (va t) (m * a t) * (h t - v t) *
          (y t - fir k m (v t) (m * a t)) +
        wf k (m * a t) * sec k m (v t) (va t) (m * a t) * turn k m (h t) (m * a t) *
          (1 + alo k (m * a t) (x t) (z t))) t := by
  have p := wf_pos S.kpos (m * a t)
  have d1 := (d_per S).fun_sub (d_sec S)
  have d2 := (y_rate S).fun_sub (d_fir S)
  have d3 := (d_alo S).const_add 1
  have d := (((d_wf S).fun_mul (((d1.fun_mul d1).fun_add (d2.fun_mul d2)).fun_add
    (d3.fun_mul d3)))).div_const 2
  have e1 : (fun s => exen k m (v s) (va s) (m * a s) (x s) (y s) (z s)) = fun s =>
      wf k (m * a s) * ((per k (m * a s) (x s) (z s) - sec k m (v s) (va s) (m * a s)) *
        (per k (m * a s) (x s) (z s) - sec k m (v s) (va s) (m * a s)) +
        (y s - fir k m (v s) (m * a s)) * (y s - fir k m (v s) (m * a s)) +
        (1 + alo k (m * a s) (x s) (z s)) * (1 + alo k (m * a s) (x s) (z s))) / 2 := by
    funext s
    unfold exen dist2
    ring
  rw [e1]
  refine d.congr_deriv ?_
  unfold dist2

  have f1 : fir k m (v t) (m * a t) = -(k * m * v t / (2 * wf k (m * a t) ^ 3)) := rfl
  have f2 : sec k m (v t) (va t) (m * a t) = v t * qu k m (v t) (va t) (m * a t) := rfl
  have f3 : turn k m (h t) (m * a t) = -(k * m * h t / wf k (m * a t) ^ 2) := rfl
  obtain ⟨A, hA⟩ : ∃ A, A = alo k (m * a t) (x t) (z t) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = per k (m * a t) (x t) (z t) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = secD k m (v t) (va t) (vaa t) (m * a t) := ⟨_, rfl⟩
  rw [f1, f2, f3, ← hA, ← hB, ← hc]
  obtain ⟨q, hq⟩ : ∃ q, q = qu k m (v t) (va t) (m * a t) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = wf k (m * a t) := ⟨_, rfl⟩
  rw [← hq, ← hw]
  rw [← hw] at p
  have p' := p.ne'
  field_simp
  ring


/-- The energy above the instantaneous vacuum changes only by the mass. -/
theorem d_vacuum (S : Mover k m a h v va vaa x y z t) :
    HasDerivAt (fun s => wf k (m * a s) * (1 + alo k (m * a s) (x s) (z s)))
      (-(m * h t * sca k (m * a t) (x t) (z t))) t := by
  have p := wf_pos S.kpos (m * a t)
  refine ((d_wf S).fun_mul ((d_alo S).const_add 1)).congr_deriv ?_
  unfold sca turn

  have p' := p.ne'
  field_simp
  ring


end Rates

end QBIR81N314ModeFrame
#print axioms QBIR81N314ModeFrame.wf_pos
#print axioms QBIR81N314ModeFrame.wf_sq
#print axioms QBIR81N314ModeFrame.wf_ge
#print axioms QBIR81N314ModeFrame.d_wf
#print axioms QBIR81N314ModeFrame.d_alo
#print axioms QBIR81N314ModeFrame.d_per
#print axioms QBIR81N314ModeFrame.y_rate
#print axioms QBIR81N314ModeFrame.d_fir
#print axioms QBIR81N314ModeFrame.d_sec
#print axioms QBIR81N314ModeFrame.d_exen
#print axioms QBIR81N314ModeFrame.d_vacuum

namespace QBIR81ModeDiffEnvelope

set_option maxHeartbeats 4000000

open QBIR77ModeEnergy QBIR77dEnvelope QBIR77eScaledEnvelope

theorem mode_diff_real {k t m M U W M' U' W' π Pz A δ d : ℝ} (hk : 0 < k) (ht : 0 < t) (ht1 : t ≤ 1)
    (hkt : k * t = 1 / 2) (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (hc : W ^ 2 + 2 * W + U ^ 2 = 0) (hc' : W' ^ 2 + 2 * W' + U' ^ 2 = 0)
    (hW : |W| ≤ 1 / 4) (hW' : |W'| ≤ 1 / 4) (hπ : 0 ≤ π) (hπPz : π ≤ Pz) (hA : 0 ≤ A)
    (hδ : 0 ≤ δ) (hd : 0 ≤ d)
    (hP : |Pd k M U| ≤ m * (t ^ 2 * π)) (hP' : |Pd k M' U'| ≤ m * (t ^ 2 * π))
    (hM : |M| ≤ m * A) (hM' : |M'| ≤ m * A)
    (hU : |U| ≤ m * (t * (t * π + 2 * A))) (hU' : |U'| ≤ m * (t * (t * π + 2 * A)))
    (hdP : |Pd k M U - Pd k M' U'| ≤ m * (t ^ 2 * δ)) (hdM : |M - M'| ≤ m * d)
    (hdU : |U - U'| ≤ m * (t * (t * δ + 2 * d))) :
    2 * k ^ 2 * |Fm k M U W - Fm k M' U' W'| ≤
      m ^ 2 * (t * Pz * δ / 4 +
        t ^ 3 * (1 / 2 * Pz * (Pz + 4 * A) + 1 / 2 * (Pz + 2 * A) ^ 4) *
          (Pz * δ + 2 * δ * A + 2 * Pz * d + 2 * (Pz + 2 * A) ^ 3 * (δ + 2 * d)) / 4 +
        t ^ 2 * ((Pz * δ + 2 * δ * A + 2 * Pz * d + 2 * (Pz + 2 * A) ^ 3 * (δ + 2 * d)) * A ^ 2 +
          2 * (1 / 2 * Pz * (Pz + 4 * A) + 1 / 2 * (Pz + 2 * A) ^ 4) * A * d) / 2) := by
  have htπ0 : 0 ≤ t * π := mul_nonneg ht.le hπ
  have hp0 : 0 ≤ t ^ 2 * π := mul_nonneg (sq_nonneg t) hπ
  have hu0 : 0 ≤ t * (t * π + 2 * A) := mul_nonneg ht.le (by linarith)
  have hdp0 : 0 ≤ t ^ 2 * δ := mul_nonneg (sq_nonneg t) hδ
  have hdu0 : 0 ≤ t * (t * δ + 2 * d) := mul_nonneg ht.le (by have := mul_nonneg ht.le hδ; linarith)
  have hE := env_diff_scaled hk hm0 hm1 hc hc' hW hW' hP hP' hM hM' hU hU' hdP hdM hdU
    hp0 hA hu0 hdp0 hd hdu0
  have hk1 : 1 / k = 2 * t := by
    have hk0 : k ≠ 0 := hk.ne'
    rw [div_eq_iff hk0]
    linarith
  have hk2 : 1 / k ^ 2 = 4 * t ^ 2 := by
    rw [← one_div_pow, hk1]
    ring
  rw [hk1, hk2] at hE
  have hk3 : k ^ 3 * t ^ 3 = 1 / 8 := by
    rw [← mul_pow, hkt]
    norm_num
  set σ := 1 / 2 * π * (t * π + 4 * A) + 1 / 2 * t * (t * π + 2 * A) ^ 4 with hσ
  set τ := t * π * δ + 2 * δ * A + 2 * π * d + 2 * t * (t * π + 2 * A) ^ 3 * (t * δ + 2 * d) with hτ
  set Sb := 1 / 2 * Pz * (Pz + 4 * A) + 1 / 2 * (Pz + 2 * A) ^ 4 with hSb
  set Tb := Pz * δ + 2 * δ * A + 2 * Pz * d + 2 * (Pz + 2 * A) ^ 3 * (δ + 2 * d) with hTb
  have hq : 1 / 2 * (t ^ 2 * π) * (t ^ 2 * π + 2 * (2 * t) * A) + 1 / 2 * (t * (t * π + 2 * A)) ^ 4 =
      t ^ 3 * σ := by
    rw [hσ]
    ring
  have hdq : t ^ 2 * π * (t ^ 2 * δ) + 2 * t * (t ^ 2 * δ * A + t ^ 2 * π * d) +
      2 * (t * (t * π + 2 * A)) ^ 3 * (t * (t * δ + 2 * d)) = t ^ 3 * τ := by
    rw [hτ]
    ring
  rw [hq, hdq] at hE
  have e1 : k ^ 3 * (2 * (t ^ 2 * π) * (t ^ 2 * δ) + 2 * (t ^ 3 * σ) * (t ^ 3 * τ) +
      4 * t ^ 2 * (t ^ 3 * τ * A ^ 2 + t ^ 3 * σ * (2 * A * d))) =
      (k ^ 3 * t ^ 3) * (2 * t * π * δ + 2 * t ^ 3 * σ * τ + 4 * t ^ 2 * (τ * A ^ 2 + 2 * σ * A * d)) := by
    ring
  rw [e1, hk3] at hE
  -- bounds
  have hPz0 : 0 ≤ Pz := le_trans hπ hπPz
  have htπ : t * π ≤ Pz := by
    have := mul_le_mul ht1 hπPz hπ zero_le_one
    linarith
  have hσ0 : 0 ≤ σ := by
    rw [hσ]
    have a : 0 ≤ t * π + 4 * A := by linarith
    have b : 0 ≤ (t * π + 2 * A) ^ 4 := by positivity
    have c := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hπ) a
    have d2 := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) ht.le) b
    linarith
  have hσS : σ ≤ Sb := by
    rw [hσ, hSb]
    have a : 1 / 2 * π * (t * π + 4 * A) ≤ 1 / 2 * Pz * (Pz + 4 * A) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    have b0 : 0 ≤ t * π + 2 * A := by linarith
    have b1 : (t * π + 2 * A) ^ 4 ≤ (Pz + 2 * A) ^ 4 := pow_le_pow_left₀ b0 (by linarith) 4
    have b2 : t * (t * π + 2 * A) ^ 4 ≤ 1 * (Pz + 2 * A) ^ 4 :=
      mul_le_mul ht1 b1 (by positivity) zero_le_one
    linarith
  have htδ : t * δ ≤ δ := mul_le_of_le_one_left hδ ht1
  have hτ0 : 0 ≤ τ := by
    rw [hτ]
    have a := mul_nonneg htπ0 hδ
    have b := mul_nonneg (mul_nonneg two_pos.le hδ) hA
    have c := mul_nonneg (mul_nonneg two_pos.le hπ) hd
    have d2 : 0 ≤ 2 * t * (t * π + 2 * A) ^ 3 * (t * δ + 2 * d) :=
      mul_nonneg (mul_nonneg (mul_nonneg two_pos.le ht.le) (pow_nonneg (by linarith) 3))
        (by have := mul_nonneg ht.le hδ; linarith)
    linarith
  have hτT : τ ≤ Tb := by
    rw [hτ, hTb]
    have a : t * π * δ ≤ Pz * δ := mul_le_mul_of_nonneg_right htπ hδ
    have c : 2 * π * d ≤ 2 * Pz * d := by
      have := mul_le_mul_of_nonneg_right hπPz hd
      linarith
    have b0 : 0 ≤ t * π + 2 * A := by linarith
    have b1 : (t * π + 2 * A) ^ 3 ≤ (Pz + 2 * A) ^ 3 := pow_le_pow_left₀ b0 (by linarith) 3
    have b2 : t * δ + 2 * d ≤ δ + 2 * d := by linarith
    have b3 : (t * π + 2 * A) ^ 3 * (t * δ + 2 * d) ≤ (Pz + 2 * A) ^ 3 * (δ + 2 * d) :=
      mul_le_mul b1 b2 (by have := mul_nonneg ht.le hδ; linarith) (pow_nonneg (by linarith) 3)
    have b5 : 0 ≤ (t * π + 2 * A) ^ 3 * (t * δ + 2 * d) :=
      mul_nonneg (pow_nonneg b0 3) (by have := mul_nonneg ht.le hδ; linarith)
    have b4 : t * ((t * π + 2 * A) ^ 3 * (t * δ + 2 * d)) ≤ 1 * ((Pz + 2 * A) ^ 3 * (δ + 2 * d)) :=
      mul_le_mul ht1 b3 b5 zero_le_one
    linarith
  have s1 : 2 * t * π * δ ≤ 2 * t * Pz * δ := by
    have := mul_le_mul_of_nonneg_left hπPz (mul_nonneg two_pos.le ht.le)
    exact mul_le_mul_of_nonneg_right this hδ
  have s2 : 2 * t ^ 3 * σ * τ ≤ 2 * t ^ 3 * Sb * Tb := by
    have a : σ * τ ≤ Sb * Tb := mul_le_mul hσS hτT hτ0 (le_trans hσ0 hσS)
    have b := mul_le_mul_of_nonneg_left a (mul_nonneg two_pos.le (pow_nonneg ht.le 3))
    have e1 : 2 * t ^ 3 * σ * τ = 2 * t ^ 3 * (σ * τ) := by ring
    have e2 : 2 * t ^ 3 * Sb * Tb = 2 * t ^ 3 * (Sb * Tb) := by ring
    linarith
  have s3 : 4 * t ^ 2 * (τ * A ^ 2 + 2 * σ * A * d) ≤ 4 * t ^ 2 * (Tb * A ^ 2 + 2 * Sb * A * d) := by
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) (sq_nonneg t))
    have a := mul_le_mul_of_nonneg_right hτT (sq_nonneg A)
    have b : 2 * σ * A * d ≤ 2 * Sb * A * d := by
      have := mul_le_mul_of_nonneg_right hσS (mul_nonneg hA hd)
      have e1 : 2 * σ * A * d = 2 * (σ * (A * d)) := by ring
      have e2 : 2 * Sb * A * d = 2 * (Sb * (A * d)) := by ring
      linarith
    linarith
  have s4 : 1 / 8 * (2 * t * π * δ + 2 * t ^ 3 * σ * τ + 4 * t ^ 2 * (τ * A ^ 2 + 2 * σ * A * d)) ≤
      t * Pz * δ / 4 + t ^ 3 * Sb * Tb / 4 + t ^ 2 * (Tb * A ^ 2 + 2 * Sb * A * d) / 2 := by linarith
  have s5 := mul_le_mul_of_nonneg_left s4 (sq_nonneg m)
  linarith

end QBIR81ModeDiffEnvelope
#print axioms QBIR81ModeDiffEnvelope.mode_diff_real

namespace QBIR81EnergyCoefficients
noncomputable def Sbf (Pz A : ℝ) : ℝ := 1 / 2 * Pz * (Pz + 4 * A) + 1 / 2 * (Pz + 2 * A) ^ 4
/-- Coefficient of `δ` in `Tb`. -/
noncomputable def Tcf (Pz A : ℝ) : ℝ := Pz + 2 * A + 2 * (Pz + 2 * A) ^ 3
/-- Coefficient of `d` in `Tb`. -/
noncomputable def Tdf (Pz A : ℝ) : ℝ := 2 * Pz + 4 * (Pz + 2 * A) ^ 3
/-- The `t² d` coefficient. -/
noncomputable def D1f (Pz A c : ℝ) : ℝ :=
  Pz * c / 4 + Sbf Pz A * (Tcf Pz A * c + Tdf Pz A) / 4 + (A ^ 2 * (Tcf Pz A * c + Tdf Pz A) + 2 * Sbf Pz A * A) / 2
/-- The `Δ` coefficient. -/
noncomputable def D2f (Pz A : ℝ) : ℝ := Pz + Sbf Pz A * Tcf Pz A + 2 * A ^ 2 * Tcf Pz A

theorem coef_nonneg {Pz A c : ℝ} (hPz : 0 ≤ Pz) (hA : 0 ≤ A) (hc : 0 ≤ c) :
    0 ≤ Sbf Pz A ∧ 0 ≤ Tcf Pz A ∧ 0 ≤ Tdf Pz A ∧ 0 ≤ D1f Pz A c ∧ 0 ≤ D2f Pz A := by
  have h1 : 0 ≤ Pz + 2 * A := by linarith
  have h2 : 0 ≤ (Pz + 2 * A) ^ 3 := pow_nonneg h1 3
  have h4 : 0 ≤ (Pz + 2 * A) ^ 4 := pow_nonneg h1 4
  have hS : 0 ≤ Sbf Pz A := by
    unfold Sbf
    have a := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hPz) (by linarith : (0 : ℝ) ≤ Pz + 4 * A)
    linarith
  have hT : 0 ≤ Tcf Pz A := by unfold Tcf; linarith
  have hD : 0 ≤ Tdf Pz A := by unfold Tdf; linarith
  have hTT : 0 ≤ Tcf Pz A * c + Tdf Pz A := add_nonneg (mul_nonneg hT hc) hD
  refine ⟨hS, hT, hD, ?_, ?_⟩
  · unfold D1f
    have a := mul_nonneg hPz hc
    have b := mul_nonneg hS hTT
    have c2 := mul_nonneg (sq_nonneg A) hTT
    have d2 := mul_nonneg (mul_nonneg hS hA) (by norm_num : (0 : ℝ) ≤ 2)
    linarith
  · unfold D2f
    have a := mul_nonneg hS hT
    have b := mul_nonneg (sq_nonneg A) hT
    linarith

/-- **Collapse** of the difference envelope: `X ≤ D1 t² d + D2 Δ` for `0 ≤ t ≤ 1`. -/
theorem diff_collapse {t Pz A c d Δ : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hPz : 0 ≤ Pz) (hA : 0 ≤ A)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hΔ : 0 ≤ Δ) :
    t * Pz * (c * t * d +
          4 * Δ) / 4 +
        t ^ 3 * (1 / 2 * Pz * (Pz + 4 * A) + 1 / 2 * (Pz + 2 * A) ^ 4) *
          (Pz * (c * t * d +
              4 * Δ) +
            2 * (c * t * d +
              4 * Δ) * A +
            2 * Pz * d + 2 * (Pz + 2 * A) ^ 3 * ((c * t * d +
              4 * Δ) + 2 * d)) / 4 +
        t ^ 2 * ((Pz * (c * t * d +
              4 * Δ) +
            2 * (c * t * d +
              4 * Δ) * A +
            2 * Pz * d + 2 * (Pz + 2 * A) ^ 3 * ((c * t * d +
              4 * Δ) + 2 * d)) * A ^ 2 +
          2 * (1 / 2 * Pz * (Pz + 4 * A) + 1 / 2 * (Pz + 2 * A) ^ 4) * A * d) / 2 ≤
      D1f Pz A c * t ^ 2 * d + D2f Pz A * Δ := by
  obtain ⟨hS, hT, hD, -, -⟩ := coef_nonneg hPz hA hc
  have k1 : 0 ≤ 1 - t := by linarith
  have ht2 : t ^ 2 ≤ 1 := by
    have := mul_le_mul ht1 ht1 ht0 zero_le_one
    rw [one_mul] at this
    rw [sq]
    exact this
  have ht3 : t ^ 3 ≤ 1 := by
    have e : t ^ 3 = t ^ 2 * t := by ring
    rw [e]
    have := mul_le_mul ht2 ht1 ht0 zero_le_one
    rw [one_mul] at this
    exact this
  have k2 : 0 ≤ 1 - t ^ 2 := by linarith
  have k3 : 0 ≤ 1 - t ^ 3 := by linarith
  have hsq := sq_nonneg t
  have p1 : 0 ≤ Pz * Δ * (1 - t) := mul_nonneg (mul_nonneg hPz hΔ) k1
  have p2 : 0 ≤ Sbf Pz A * Tcf Pz A * c * d * t ^ 2 * (1 - t ^ 2) / 4 :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hS hT) hc) hd) hsq) k2) (by norm_num)
  have p3 : 0 ≤ Sbf Pz A * Tdf Pz A * d * t ^ 2 * (1 - t) / 4 :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hS hD) hd) hsq) k1) (by norm_num)
  have p4 : 0 ≤ Sbf Pz A * Tcf Pz A * Δ * (1 - t ^ 3) := mul_nonneg (mul_nonneg (mul_nonneg hS hT) hΔ) k3
  have p5 : 0 ≤ A ^ 2 * Tcf Pz A * c * d * t ^ 2 * (1 - t) / 2 :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg A) hT) hc) hd) hsq) k1)
      (by norm_num)
  have p6 : 0 ≤ 2 * A ^ 2 * Tcf Pz A * Δ * (1 - t ^ 2) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg A)) hT) hΔ) k2
  have key : D1f Pz A c * t ^ 2 * d + D2f Pz A * Δ - (t * Pz * (c * t * d +
          4 * Δ) / 4 +
        t ^ 3 * (1 / 2 * Pz * (Pz + 4 * A) + 1 / 2 * (Pz + 2 * A) ^ 4) *
          (Pz * (c * t * d +
              4 * Δ) +
            2 * (c * t * d +
              4 * Δ) * A +
            2 * Pz * d + 2 * (Pz + 2 * A) ^ 3 * ((c * t * d +
              4 * Δ) + 2 * d)) / 4 +
        t ^ 2 * ((Pz * (c * t * d +
              4 * Δ) +
            2 * (c * t * d +
              4 * Δ) * A +
            2 * Pz * d + 2 * (Pz + 2 * A) ^ 3 * ((c * t * d +
              4 * Δ) + 2 * d)) * A ^ 2 +
          2 * (1 / 2 * Pz * (Pz + 4 * A) + 1 / 2 * (Pz + 2 * A) ^ 4) * A * d) / 2) =
      Pz * Δ * (1 - t) + Sbf Pz A * Tcf Pz A * c * d * t ^ 2 * (1 - t ^ 2) / 4 +
        Sbf Pz A * Tdf Pz A * d * t ^ 2 * (1 - t) / 4 + Sbf Pz A * Tcf Pz A * Δ * (1 - t ^ 3) +
        A ^ 2 * Tcf Pz A * c * d * t ^ 2 * (1 - t) / 2 + 2 * A ^ 2 * Tcf Pz A * Δ * (1 - t ^ 2) := by
    unfold D1f D2f Sbf Tcf Tdf
    ring
  linarith


end QBIR81EnergyCoefficients
#print axioms QBIR81EnergyCoefficients.coef_nonneg
#print axioms QBIR81EnergyCoefficients.diff_collapse

namespace QBIR81EBP

theorem d_time_differential_identity (a v z : ℝ) (ha : a ≠ 0)
    (hz : z=v/a) : 2*a*v=2*a^2*z := by
  rw [hz]
  field_simp [ha]

end QBIR81EBP
#print axioms QBIR81EBP.d_time_differential_identity

namespace QBIR82
open Set Filter Topology
open scoped BigOperators Topology

/-- Uniform memory existence for an entire parameter family, with the same past. -/
theorem memory_family {P : Type*} (A : (ℝ → ℝ) → Prop)
    (F : P → (ℝ → ℝ) → ℝ → ℝ) (g0 : ℝ → ℝ) (R : ℝ)
    (hR : 0 ≤ R) (h0 : A g0) (hF : ∀ p g, A g → A (F p g))
    (hA : ∀ g, A g → Continuous g ∧ ∀ t, 0 ≤ t → |g t| ≤ R)
    (past : ∀ g, A g → ∀ t, t ≤ 0 → g t = g0 t)
    (lim : ∀ (s : ℕ → ℝ → ℝ) (g : ℝ → ℝ), (∀ n, A (s n)) → Continuous g →
      (∀ t, Tendsto (fun n => s n t) atTop (𝓝 (g t))) → A g)
    (lip : ∀ p (T : ℝ), 0 ≤ T → ∃ L : ℝ, 0 ≤ L ∧ ∀ g f, A g → A f → ∀ D δ : ℝ → ℝ, D 0 = 0 →
      (∀ t, HasDerivAt D (δ t) t) → (∀ t, 0 ≤ t → 0 ≤ δ t) → ∀ t ∈ Icc 0 T,
      (∀ r ∈ Icc 0 t, |g r - f r| ≤ δ r) → |F p g t - F p f t| ≤ L * D t) :
    ∃ G : P → ℝ → ℝ, ∀ p, A (G p) ∧ F p (G p) = G p := by
  classical
  have ex : ∀ p, ∃ g, A g ∧ F p g = g := fun p =>
    QBIR75FHT.memory_fixed_point hR h0 (hF p) hA past lim (lip p)
  exact ⟨fun p => Classical.choose (ex p), fun p => Classical.choose_spec (ex p)⟩

/-- Common background terms cancel, including any state-independent subtraction. -/
theorem source_cancel {P G : Type*} (B : G → ℝ → ℝ) (S : G → P → ℝ → ℝ)
    (g : G) (p q : P) (h : B g + S g p = B g + S g q) : S g p = S g q := by
  exact add_left_cancel h

/-- Separation on the realized backgrounds is sufficient for the dimension obstruction. -/
theorem realized_dimension {n : ℕ} {G P O : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (U : Set (QBIR37Chart.Vec n)) (ho : IsOpen U) (hn : U.Nonempty)
    (a : QBIR37Chart.Vec n → G) (S : G → QBIR37Chart.Vec n → O) (E : G → O)
    (eqn : ∀ w ∈ U, S (a w) w = E (a w))
    (sep : ∀ w ∈ U, Set.InjOn (S (a w)) U)
    (enc : QBIR37Chart.Vec n → P) (he : ContDiffOn ℝ 1 enc U) (dec : P → G)
    (rec : ∀ w ∈ U, dec (enc w) = a w) : n ≤ Module.finrank ℝ P := by
  apply QBIR40.exact_family_dimension U ho hn a _ enc he dec rec
  intro w hw z hz e
  apply sep w hw hw hz
  calc
    S (a w) w = E (a w) := eqn w hw
    _ = E (a z) := congrArg E e
    _ = S (a z) z := (eqn z hz).symm
    _ = S (a w) z := by rw [e]

end QBIR82
#print axioms QBIR82.memory_family
#print axioms QBIR82.source_cancel
#print axioms QBIR82.realized_dimension


namespace QBIR84Source
open Set QBIR48

-- Combine the UV sum with the infrared contribution and local counterterms.
theorem assembled_pair {ι : Type*} (b : ι → ℝ) (f g : ι → ℝ)
    (d K L x y u v : ℝ) (hb : Summable b)
    (h : ∀ i, Pr (b i) d (f i) (g i))
    (hi : Pr K d x y) (hl : Pr L d u v) :
    Pr ((∑' i, b i)+K+L) d ((∑' i, f i)+x+u) ((∑' i, g i)+y+v) :=
  pr_add (pr_add (QBIR52.pr_tsum hb h) hi) hl

theorem assembled_memory {ι α : Type*} (b : ι → ℝ) (r : α → ι → ℝ → ℝ)
    (ir loc : α → ℝ → ℝ) (g f : α) (t d K L : ℝ) (hb : Summable b)
    (h : ∀ i, Pr (b i) d (r g i t) (r f i t))
    (hi : Pr K d (ir g t) (ir f t)) (hl : Pr L d (loc g t) (loc f t)) :
    |((∑' i, r g i t)+ir g t+loc g t)-((∑' i, r f i t)+ir f t+loc f t)| ≤
      ((∑' i, b i)+K+L)*d :=
  (assembled_pair b _ _ d K L _ _ _ _ hb h hi hl).2.2

theorem assembled_continuous {ι α : Type*} (T : ℝ) (b : ι → ℝ)
    (r : α → ι → ℝ → ℝ) (ir loc : α → ℝ → ℝ) (memory : α → α → ℝ → ℝ)
    (hb : Summable b) (cont : ∀ g i, ContinuousOn (r g i) (Icc 0 T))
    (one : ∀ g f t, t ∈ Icc 0 T → ∀ i, Pr (b i) (memory g f t) (r g i t) (r f i t))
    (hi : ∀ g, ContinuousOn (ir g) (Icc 0 T)) (hl : ∀ g, ContinuousOn (loc g) (Icc 0 T)) (g : α) :
    ContinuousOn (fun t => (∑' i, r g i t)+ir g t+loc g t) (Icc 0 T) :=
  (((QBIR71.total_volterra T b r memory hb cont one).1 g).add (hi g)).add (hl g)

theorem weighted_pair {ι : Type*} [Fintype ι] (b : ι → ℝ) (f g w : ι → ℝ)
    (d W : ℝ) (h : ∀ i, Pr (b i) d (f i) (g i)) (hw : ∀ i, |w i| ≤ W) :
    Pr (∑ i, W*b i) d (∑ i, w i*f i) (∑ i, w i*g i) :=
  QBIR52.pr_sum (fun i => pr_scale (h i) (hw i))

theorem inverse_square_pair {K d x y b : ℝ} (hd : 0 ≤ d) (hb : 0 < b)
    (hx : b ≤ x) (hy : b ≤ y) (h : Pr K d x y) :
    Pr (2*((b⁻¹+b⁻¹*b⁻¹*K)*(b⁻¹+b⁻¹*b⁻¹*K))) d (x⁻¹*x⁻¹) (y⁻¹*y⁻¹) :=
  pr_mul hd (pr_inv hd hb hx hy h) (pr_inv hd hb hx hy h)

end QBIR84Source

namespace QBIR84State
open scoped BigOperators

-- Finite smooth real mode kernels: positivity on arbitrary finite test families.
def kernel {I X : Type*} [Fintype I] (w : I → ℝ) (f g : I → X → ℝ) (x y : X) : ℝ :=
  ∑ i, w i*(f i x*f i y+g i x*g i y)

theorem kernel_symm {I X : Type*} [Fintype I] (w : I → ℝ) (f g : I → X → ℝ) (x y : X) :
    kernel w f g x y = kernel w f g y x := by
  unfold kernel
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem kernel_diag {I X : Type*} [Fintype I] (w : I → ℝ) (f g : I → X → ℝ)
    (hw : ∀ i, 0 ≤ w i) (x : X) : 0 ≤ kernel w f g x x := by
  unfold kernel
  apply Finset.sum_nonneg
  intro i _
  exact mul_nonneg (hw i) (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))

theorem gram_positive {I : Type*} [Fintype I] (w f g : I → ℝ) (hw : ∀ i, 0 ≤ w i) :
    0 ≤ ∑ i, w i*(f i^2+g i^2) :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem gram_add_positive {I : Type*} [Fintype I] (w f g : I → ℝ) (B : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hB : 0 ≤ B) : 0 ≤ B+∑ i, w i*(f i^2+g i^2) :=
  add_nonneg hB (gram_positive w f g hw)

theorem commutator_unchanged (W V K : ℝ) : (W+K)-(V+K)=W-V := by ring

theorem mode_diagonal (q θ : ℝ) : (q*Real.cos θ)^2+(q*Real.sin θ)^2=q^2 := by
  calc
    _ = q^2*((Real.sin θ)^2+(Real.cos θ)^2) := by ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq, mul_one]

theorem mode_kernel (q r θ φ : ℝ) :
    q*Real.cos θ*(r*Real.cos φ)+q*Real.sin θ*(r*Real.sin φ)=q*r*Real.cos (θ-φ) := by
  rw [Real.cos_sub]
  ring

theorem mode_translation (q r θ φ c : ℝ) :
    q*Real.cos (θ+c)*(r*Real.cos (φ+c))+q*Real.sin (θ+c)*(r*Real.sin (φ+c)) =
    q*r*Real.cos (θ-φ) := by
  rw [mode_kernel]
  congr 1
  ring

theorem weighted_diagonal {I : Type*} [Fintype I] (w q θ : I → ℝ) :
    (∑ i, w i*((q i*Real.cos (θ i))^2+(q i*Real.sin (θ i))^2)) = ∑ i, w i*q i^2 := by
  apply Finset.sum_congr rfl
  intro i _
  rw [mode_diagonal]

end QBIR84State

namespace QBIR84Geometry
open Set

-- Conservation in time, without dividing by the expansion rate.
theorem density_difference_derivative (a r s : ℝ → ℝ) (t v dr ds A : ℝ)
    (ha : HasDerivAt a v t) (hr : HasDerivAt r dr t) (hs : HasDerivAt s ds t)
    (h₁ : a t*dr+v*(4*r t+A)=0) (h₂ : a t*ds+v*(4*s t+A)=0) :
    HasDerivAt (fun x => (a x)^4*(r x-s x)) 0 t := by
  have h := (ha.pow 4).mul (hr.sub hs)
  have e : 4*(a t)^3*v*(r t-s t)+(a t)^4*(dr-ds)=0 := by
    linear_combination (a t)^3*(h₁-h₂)
  convert h using 1
  simp <;> nlinarith [e]

theorem trace_pressure_difference (r s p q : ℝ) (h : -r+3*p = -s+3*q) :
    p-q=(r-s)/3 := by linarith

theorem trace_density_pressure_unique (r s p q : ℝ) (h : -r+3*p = -s+3*q) (hr : r=s) : p=q := by linarith

theorem trace_source_separation (B m a x y : ℝ) (hm : m ≠ 0) (ha : a ≠ 0)
    (h : B-m^2/a^2*x=B-m^2/a^2*y) : x=y := by
  have hn : m^2/a^2 ≠ 0 := div_ne_zero (pow_ne_zero _ hm) (pow_ne_zero _ ha)
  have e : (m^2/a^2)*(x-y)=0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left hn)

theorem constraint_source_separation (a g C r s : ℝ) (ha : a ≠ 0) (hg : g ≠ 0)
    (h : C-g*a^4*r=C-g*a^4*s) : r=s := by
  have hn : g*a^4 ≠ 0 := mul_ne_zero hg (pow_ne_zero _ ha)
  have e : (g*a^4)*(r-s)=0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left hn)

end QBIR84Geometry

#print axioms QBIR84Source.assembled_pair
#print axioms QBIR84Source.assembled_memory
#print axioms QBIR84Source.assembled_continuous
#print axioms QBIR84Source.weighted_pair
#print axioms QBIR84Source.inverse_square_pair
#print axioms QBIR84State.kernel_symm
#print axioms QBIR84State.kernel_diag
#print axioms QBIR84State.gram_positive
#print axioms QBIR84State.gram_add_positive
#print axioms QBIR84State.commutator_unchanged
#print axioms QBIR84State.mode_diagonal
#print axioms QBIR84State.mode_kernel
#print axioms QBIR84State.mode_translation
#print axioms QBIR84State.weighted_diagonal
#print axioms QBIR84Geometry.density_difference_derivative
#print axioms QBIR84Geometry.trace_pressure_difference
#print axioms QBIR84Geometry.trace_density_pressure_unique
#print axioms QBIR84Geometry.trace_source_separation
#print axioms QBIR84Geometry.constraint_source_separation

namespace QBIR86Source
open Set QBIR48

-- A common summable majorant also controls the integrated source response.
theorem integrated_source {u du D δ : ℝ → ℝ} {t L : ℝ}
    (hu : ∀ s, HasDerivAt u (du s) s) (hD : ∀ s, HasDerivAt D (δ s) s)
    (u0 : u 0 = 0) (D0 : D 0 = 0) (ht : 0 ≤ t)
    (h : ∀ s ∈ Icc 0 t, |du s| ≤ L*δ s) : |u t| ≤ L*D t := by
  apply QBIR41.primitive_le hu (fun s => (hD s).const_mul L) u0 _ ht h
  simp [D0]

theorem assembled_uniform {ι : Type*} (b : ι → ℝ) (f g : ι → ℝ)
    (d K L x y u v C : ℝ) (hb : Summable b) (hd : 0 ≤ d)
    (h : ∀ i, Pr (b i) d (f i) (g i)) (hi : Pr K d x y) (hl : Pr L d u v)
    (hC : (∑' i, b i)+K+L ≤ C) :
    Pr C d ((∑' i, f i)+x+u) ((∑' i, g i)+y+v) :=
  pr_mono hd hC (QBIR84Source.assembled_pair b f g d K L x y u v hb h hi hl)

end QBIR86Source

namespace QBIR86State
open MeasureTheory FHTN3Wavefront FHTN2Microlocal

-- A bounded smooth perturbation preserves the exact wavefront set.
theorem smooth_add_wavefront {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    (W : TemperedDistribution X ℂ) (K : X → ℂ)
    (hK : MemLp K ⊤ (volume : Measure X))
    (hs : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) K) :
    wavefront (W + QBIR51Distribution.regular volume K hK) = wavefront W := by
  apply QBIR51Microlocal.wavefront_regular_transfer _ _ K hK hs
  abel

-- Smoothness of the finite Gram kernel on a common coordinate domain.
theorem kernel_smooth {I X : Type*} [Fintype I] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (w : I → ℝ) (f g : I → X → ℝ) (y : X)
    (hf : ∀ i, ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (f i))
    (hg : ∀ i, ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (g i)) :
    ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (fun x => QBIR84State.kernel w f g x y) := by
  unfold QBIR84State.kernel
  exact ContDiff.sum fun i _ => contDiff_const.mul (((hf i).mul contDiff_const).add ((hg i).mul contDiff_const))

end QBIR86State

namespace QBIR86Geometry
open Set

-- Equal trace and one common initial density determine density on a convex interval,
-- even at turning points of the scale factor.
theorem density_unique_time (a r s v dr ds A : ℝ → ℝ) (U : Set ℝ)
    (hU : Convex ℝ U) (h0 : 0 ∈ U) (ha0 : ∀ t ∈ U, a t ≠ 0)
    (ha : ∀ t ∈ U, HasDerivAt a (v t) t)
    (hr : ∀ t ∈ U, HasDerivAt r (dr t) t) (hs : ∀ t ∈ U, HasDerivAt s (ds t) t)
    (h₁ : ∀ t ∈ U, a t*dr t+v t*(4*r t+A t)=0)
    (h₂ : ∀ t ∈ U, a t*ds t+v t*(4*s t+A t)=0)
    (hi : r 0 = s 0) : ∀ t ∈ U, r t = s t := by
  have e := QBIR29.interval_constant U hU h0 (fun t => (a t)^4*(r t-s t))
    (fun t ht => QBIR84Geometry.density_difference_derivative a r s t (v t) (dr t) (ds t) (A t)
      (ha t ht) (hr t ht) (hs t ht) (h₁ t ht) (h₂ t ht)) (by simp [hi])
  intro t ht
  exact sub_eq_zero.mp ((mul_eq_zero.mp (e t ht)).resolve_left (pow_ne_zero _ (ha0 t ht)))

end QBIR86Geometry

namespace QBIR86Separation
open Set

-- Actual trace observations separate the finite spectral weights on a common background.
theorem trace_weights {I : Type*} [Fintype I] [DecidableEq I]
    (k c d : I → ℝ) (hk : Function.Injective k) (U : I → ℕ → ℝ → ℝ)
    (V D a B : ℝ → ℝ) (m : ℝ) (s : Set ℝ) (hs : IsOpen s) (hc : Convex ℝ s) (hz : 0 ∈ s)
    (hm : m ≠ 0) (ha : ∀ t ∈ s, a t ≠ 0)
    (hd : ∀ i j t, j < 3 → t ∈ s → HasDerivAt (U i j) (U i (j+1) t) t)
    (he : ∀ i t, t ∈ s → U i 3 t = -4*(k i+V t)*U i 1 t-2*D t*U i 0 t)
    (h0 : ∀ i, U i 0 0 = 1) (h2 : ∀ i, U i 2 0 = -2*k i-2*V 0)
    (obs : ∀ t ∈ s, B t-m^2/(a t)^2*QBIR27.moment k c U 0 0 t =
      B t-m^2/(a t)^2*QBIR27.moment k d U 0 0 t) : c = d := by
  have hzero : c-d = 0 := QBIR27.finite_regular_separation k (c-d) hk U V D s hs hz hd he h0 h2
    (fun f hf hzero => QBIR29.interval_constant s hc hz f hf hzero) (by
      intro t ht
      have e := QBIR84Geometry.trace_source_separation (B t) m (a t) _ _ hm (ha t ht) (obs t ht)
      unfold QBIR27.moment at e ⊢
      simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr e)
  exact sub_eq_zero.mp hzero

end QBIR86Separation

#print axioms QBIR86Source.integrated_source
#print axioms QBIR86Source.assembled_uniform
#print axioms QBIR86State.smooth_add_wavefront
#print axioms QBIR86State.kernel_smooth
#print axioms QBIR86Geometry.density_unique_time
#print axioms QBIR86Separation.trace_weights


namespace QBIR87
open Set QBIR48
open scoped BigOperators

-- Uniform finite state perturbations can be added to a controlled vacuum source.
theorem perturbed_source {I : Type*} [Fintype I] (b : I → ℝ)
    (f g w : I → ℝ) (d W K x y : ℝ)
    (h : ∀ i, Pr (b i) d (f i) (g i)) (hw : ∀ i, |w i| ≤ W)
    (hv : Pr K d x y) :
    Pr (K + ∑ i, W*b i) d (x + ∑ i, w i*f i) (y + ∑ i, w i*g i) :=
  pr_add hv (QBIR84Source.weighted_pair b f g w d W h hw)

-- The full source is controlled uniformly over a bounded weight chart.
theorem full_source {I J : Type*} [Fintype J] (b : I → ℝ) (c : J → ℝ)
    (f g : I → ℝ) (u v w : J → ℝ) (d K L x y z r W : ℝ)
    (hb : Summable b) (h : ∀ i, Pr (b i) d (f i) (g i))
    (hi : Pr K d x y) (hl : Pr L d z r)
    (hc : ∀ j, Pr (c j) d (u j) (v j)) (hw : ∀ j, |w j| ≤ W) :
    Pr (((∑' i, b i)+K+L)+∑ j, W*c j) d
      (((∑' i, f i)+x+z)+∑ j, w j*u j)
      (((∑' i, g i)+y+r)+∑ j, w j*v j) :=
  perturbed_source c u v w d W _ _ _ hc hw
    (QBIR84Source.assembled_pair b f g d K L x y z r hb h hi hl)

-- Joint smoothness on the product, not merely smoothness in one argument.
theorem kernel_joint_smooth {I X : Type*} [Fintype I] [NormedAddCommGroup X]
    [NormedSpace ℝ X] (w : I → ℝ) (f g : I → X → ℝ)
    (hf : ∀ i, ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (f i))
    (hg : ∀ i, ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (g i)) :
    ContDiff ℝ ((⊤ : ENat) : WithTop ENat)
      (fun p : X × X => QBIR84State.kernel w f g p.1 p.2) := by
  unfold QBIR84State.kernel
  exact ContDiff.sum fun i _ => contDiff_const.mul
    ((((hf i).comp contDiff_fst).mul ((hf i).comp contDiff_snd)).add
      (((hg i).comp contDiff_fst).mul ((hg i).comp contDiff_snd)))

-- A common geometric constraint and trace fix both density and pressure.
theorem stress_unique (a g C r s p q : ℝ) (ha : a ≠ 0) (hg : g ≠ 0)
    (hc : C-g*a^4*r=C-g*a^4*s) (ht : -r+3*p = -s+3*q) :
    r=s ∧ p=q := by
  have e := QBIR84Geometry.constraint_source_separation a g C r s ha hg hc
  exact ⟨e, QBIR84Geometry.trace_density_pressure_unique r s p q ht e⟩

-- A finite-dimensional reconstruction cannot encode an arbitrarily large open chart.
theorem dimension_failure {n : ℕ} {G P O : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (U : Set (QBIR37Chart.Vec n)) (ho : IsOpen U) (hn : U.Nonempty)
    (a : QBIR37Chart.Vec n → G) (S : G → QBIR37Chart.Vec n → O) (E : G → O)
    (eqn : ∀ w ∈ U, S (a w) w = E (a w))
    (sep : ∀ w ∈ U, Set.InjOn (S (a w)) U)
    (hd : Module.finrank ℝ P < n) :
    ¬ ∃ (enc : QBIR37Chart.Vec n → P) (dec : P → G),
      ContDiffOn ℝ 1 enc U ∧ ∀ w ∈ U, dec (enc w) = a w := by
  rintro ⟨enc, dec, he, rec⟩
  exact (not_le_of_gt hd) (QBIR82.realized_dimension U ho hn a S E eqn sep enc he dec rec)

end QBIR87
#print axioms QBIR87.perturbed_source
#print axioms QBIR87.full_source
#print axioms QBIR87.kernel_joint_smooth
#print axioms QBIR87.stress_unique
#print axioms QBIR87.dimension_failure
