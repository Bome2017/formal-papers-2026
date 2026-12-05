module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferdinand Kafando, Jean Kaboré, Ibrahim
   Nonkané, "Differential Operators on $G(r,n)$-Invariant Functions", arXiv:2608.18139,
   https://arxiv.org/abs/2608.18139. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.ComplexReflectionGroup.Monomial
public import Papers.arxiv_2608_18139.FaaDiBruno
public import Papers.arxiv_2608_18139.TransferPrinciple

import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Resolution of $\Delta_{i_0}$ at the Origin and Leibniz Rule on $\widetilde{\Omega}$

This module formalizes the origin resolution theorem, the polydisc stabilizer-stability remark,
and the extended Leibniz rule from Section 8.2 of `arXiv:2608.18139`, all under standard Lean
axioms.

## Main declarations

- `coordScale_mem_imprimitiveGroupG1`, `polydisc_stable_coordScale`, `isOpen_extendedDomain`,
  `extendedDomain_stable_imprimitiveGroupG1`: stabilizer membership and stability of polydiscs
  centered on $\{x_{i_0} = 0\}$ and of $\widetilde{\Omega}$.
- `iteratedPartialDeriv_eq_zero_of_stabilizer_invariant`: vanishing of $\partial_{x_{i_0}}^m
  \varphi(x)$ whenever $r \nmid m$ at $x_{i_0} = 0$.
- `deltaOpOriginExt`, `resolution_deltaOp_origin_of_open`, `resolution_deltaOp_origin`,
  `resolution_deltaOp_origin_unique`, `resolution_deltaOp_origin_of_grnInvariant`,
  `resolution_deltaOp_origin_extendedDomain`: explicit holomorphic extension of $\Delta_{i_0}
  \varphi$ across $\{x_{i_0} = 0\}$ with value $(r!)^{-1} \partial_{x_{i_0}}^r \varphi$.
- `deltaOp_origin_leibniz`, `deltaOp_origin_leibniz_of_grnInvariant`,
  `iteratedPartialDeriv_origin_leibniz`: Leibniz rule for the extended operator at $x_{i_0} = 0$.

## Source correspondence

- `manuscript.tex` (`arXiv:2608.18139`, Section 8.2):
  - Polydisc stability remark: `coordScale_mem_imprimitiveGroupG1`, `polydisc_stable_coordScale`.
  - `\label{thm:origine}`: `iteratedPartialDeriv_eq_zero_of_stabilizer_invariant`,
    `deltaOpOriginExt`, `resolution_deltaOp_origin_of_open`, `resolution_deltaOp_origin`,
    `resolution_deltaOp_origin_unique`, `resolution_deltaOp_origin_of_grnInvariant`,
    `resolution_deltaOp_origin_extendedDomain`.
  - `\label{cor:leibniz-origine}`: `deltaOp_origin_leibniz`,
    `deltaOp_origin_leibniz_of_grnInvariant`, `iteratedPartialDeriv_origin_leibniz`.
-/

@[expose] public section

namespace Papers.arxiv_2608_18139

section StabilizerAndDomains

/-- For every $u \in \mu_r(\mathbb{C})$ and coordinate index $i_0$, the single-coordinate scaling
$t_{i_0}^{(u)}$ belongs to
$G(r, n) = \mathrm{imprimitiveGroupG1}(\mathbb{C}, \mathrm{Fin}\, n, r)$. -/
theorem coordScale_mem_imprimitiveGroupG1 {n r : ℕ} (i₀ : Fin n) (u : rootsOfUnity r ℂ) :
    ComplexReflectionGroup.coordScaleLinearEquiv i₀ (u : ℂˣ) ∈
      ComplexReflectionGroup.imprimitiveGroupG1 ℂ (Fin n) r := by
  refine ComplexReflectionGroup.mem_imprimitiveGroupG1_iff.mpr ⟨Pi.mulSingle i₀ u, 1, ?_⟩
  ext v j
  by_cases hj : j = i₀
  · subst hj
    simp [ComplexReflectionGroup.coordScaleLinearEquiv_apply]
  · simp [hj, ComplexReflectionGroup.coordScaleLinearEquiv_apply]

/-- For $1 \le r$ and a center $x^0 \in \mathbb{C}^n$ with $x_{i_0}^0 = 0$, every coordinate
scaling $t_{i_0}^{(u)}$ ($u \in \mu_r(\mathbb{C})$) maps any open polydisc centered at $x^0$
into itself. -/
theorem polydisc_stable_coordScale {n r : ℕ} (hr : 1 ≤ r) (i₀ : Fin n)
    {x₀ : Fin n → ℂ} (hx₀ : x₀ i₀ = 0) (R : Fin n → ℝ) (u : rootsOfUnity r ℂ) :
    Set.MapsTo (ComplexReflectionGroup.coordScaleLinearEquiv i₀ (u : ℂˣ))
      (Set.univ.pi fun i ↦ Metric.ball (x₀ i) (R i))
      (Set.univ.pi fun i ↦ Metric.ball (x₀ i) (R i)) := by
  intro z hz i _
  have hzi := hz i (Set.mem_univ i)
  simp only [ComplexReflectionGroup.coordScaleLinearEquiv_apply, Metric.mem_ball,
    dist_eq_norm] at hzi ⊢
  by_cases hi : i = i₀
  · subst hi
    have hnorm : ‖((u : ℂˣ) : ℂ)‖ = 1 :=
      Complex.norm_eq_one_of_pow_eq_one (n := r)
        (by rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity r (u : ℂˣ)).mp u.2,
          Units.val_one]) (by omega)
    simp only [↓reduceIte, hx₀, sub_zero, norm_mul, hnorm, one_mul]
    simpa only [hx₀, sub_zero] using hzi
  · simp only [hi, ↓reduceIte, one_mul]
    exact hzi

/-- The extended domain $\widetilde{\Omega} = \mathbb{C}^n \setminus \{x \mid \exists i \neq j,\,
x_i = x_j = 0\}$ is open in $\mathbb{C}^n$. -/
theorem isOpen_extendedDomain (n : ℕ) : IsOpen (extendedDomain n) := by
  have heq : extendedDomain n =
      ⋂ p : {p : Fin n × Fin n // p.1 ≠ p.2},
        ({x : Fin n → ℂ | x p.1.1 ≠ 0} ∪ {x : Fin n → ℂ | x p.1.2 ≠ 0}) := by
    ext x
    simp only [mem_extendedDomain_iff, Set.mem_iInter, Set.mem_union, Subtype.forall,
      Prod.forall, Set.mem_ofPred_eq]
  rw [heq]
  refine isOpen_iInter_of_finite fun p ↦ ?_
  exact ((isClosed_eq (continuous_apply p.1.1) continuous_const).isOpen_compl).union
    ((isClosed_eq (continuous_apply p.1.2) continuous_const).isOpen_compl)

/-- The extended domain $\widetilde{\Omega}$ is stable under $G(r, n)$. -/
theorem extendedDomain_stable_imprimitiveGroupG1 (n r : ℕ) :
    ∀ g ∈ ComplexReflectionGroup.imprimitiveGroupG1 ℂ (Fin n) r,
      Set.MapsTo g (extendedDomain n) (extendedDomain n) := by
  intro g hg x hx
  rcases ComplexReflectionGroup.mem_imprimitiveGroupG1_iff.mp hg with ⟨u, σ, rfl⟩
  rw [mem_extendedDomain_iff]
  intro i j hij
  have hne : σ⁻¹ i ≠ σ⁻¹ j := σ⁻¹.injective.ne hij
  simp only [ComplexReflectionGroup.monomialLinearEquiv_apply, ne_eq, mul_eq_zero]
  rcases mem_extendedDomain_iff.mp hx (σ⁻¹ i) (σ⁻¹ j) hne with hi | hj
  · exact Or.inl (not_or.mpr ⟨(u i : ℂˣ).ne_zero, hi⟩)
  · exact Or.inr (not_or.mpr ⟨(u j : ℂˣ).ne_zero, hj⟩)

end StabilizerAndDomains

section StabilizerTaylorVanishing

private lemma continuousAt_update {n : ℕ} (x : Fin n → ℂ) (i : Fin n) (t : ℂ) :
    ContinuousAt (Function.update x i) t := by
  refine continuousAt_pi.mpr fun j ↦ ?_
  by_cases hj : j = i
  · subst hj; simp only [Function.update_self]; exact continuousAt_id
  · simp [hj, continuousAt_const]

private lemma differentiable_update {n : ℕ} (x : Fin n → ℂ) (i : Fin n) :
    Differentiable ℂ (Function.update x i) := fun t ↦
  differentiableAt_pi.mpr fun j ↦ by
    by_cases hj : j = i
    · subst hj; simpa only [Function.update_self] using differentiableAt_fun_id
    · simp only [Function.update_of_ne hj]; exact differentiableAt_const _

private lemma differentiable_update_prod {n : ℕ} (i₀ : Fin n) :
    Differentiable ℂ (fun q : (Fin n → ℂ) × ℂ ↦ Function.update q.1 i₀ q.2) := fun q ↦
  differentiableAt_pi.mpr fun j ↦ by
    by_cases hj : j = i₀
    · subst hj
      simpa only [Function.update_self] using (differentiableAt_snd : DifferentiableAt ℂ Prod.snd q)
    · simp only [Function.update_of_ne hj]
      exact (differentiableAt_apply j q.1).comp q
        (differentiableAt_fst : DifferentiableAt ℂ Prod.fst q)

private lemma iteratedDeriv_comp_const_mul_zero {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (m : ℕ) (c : ℂ) :
    iteratedDeriv m (fun t ↦ f (c * t)) 0 = c ^ m * iteratedDeriv m f 0 := by
  induction m generalizing f with
  | zero => simp
  | succ m ih =>
    have htend : Filter.Tendsto (fun t : ℂ ↦ c * t) (nhds 0) (nhds 0) := by
      simpa only [id_eq, mul_zero] using
        ((continuousAt_id (x := (0 : ℂ))).const_mul c).tendsto
    have hdiff_ev : ∀ᶠ t in nhds (0 : ℂ), DifferentiableAt ℂ f (c * t) :=
      htend.eventually (hf.eventually_analyticAt.mono fun _ hy ↦ hy.differentiableAt)
    have hderiv_ev : deriv (fun t ↦ f (c * t)) =ᶠ[nhds 0] fun t ↦ c * deriv f (c * t) :=
      hdiff_ev.mono fun t ht ↦ by
        have hc : HasDerivAt (fun s : ℂ ↦ c * s) c t := by
          simpa using (hasDerivAt_id' t).const_mul c
        have hcomp : HasDerivAt (fun s : ℂ ↦ f (c * s)) (deriv f (c * t) * c) t :=
          ht.hasDerivAt.comp t hc
        rw [hcomp.deriv, mul_comm]
    rw [iteratedDeriv_succ', hderiv_ev.iteratedDeriv_eq m, iteratedDeriv_const_mul_field,
      ih hf.deriv, iteratedDeriv_succ', pow_succ']
    ring

/-- If $\varphi : \mathbb{C}^n \to \mathbb{C}$ is holomorphic on an open set $U$ and invariant
on $U$ under the stabilizer $\{t_{i_0}^{(u)} : u \in \mu_r(\mathbb{C})\}$ ($1 \le r$), then at
any point $x \in U$ with $x_{i_0} = 0$, every iterated partial derivative
$\partial_{x_{i_0}}^m \varphi(x)$ of order $m$ not divisible by $r$ vanishes. -/
theorem iteratedPartialDeriv_eq_zero_of_stabilizer_invariant {r n : ℕ} (hr : 1 ≤ r) (i₀ : Fin n)
    {U : Set (Fin n → ℂ)} (hU : IsOpen U) {φ : (Fin n → ℂ) → ℂ}
    (hφ : DifferentiableOn ℂ φ U)
    (hinv : ∀ u : rootsOfUnity r ℂ, ∀ x ∈ U,
      φ (ComplexReflectionGroup.coordScaleLinearEquiv i₀ (u : ℂˣ) x) = φ x)
    {x : Fin n → ℂ} (hxU : x ∈ U) (hxi₀ : x i₀ = 0) {m : ℕ} (hm : ¬ r ∣ m) :
    iteratedPartialDeriv i₀ m φ x = 0 := by
  rw [iteratedPartialDeriv_eq_iteratedDeriv, hxi₀]
  let f : ℂ → ℂ := fun t ↦ φ (Function.update x i₀ t)
  have hupd0 : Function.update x i₀ 0 = x := by rw [← hxi₀, Function.update_eq_self]
  have hmem_ev : ∀ᶠ t in nhds (0 : ℂ), Function.update x i₀ t ∈ U :=
    (continuousAt_update x i₀ 0).tendsto.eventually (by rw [hupd0]; exact hU.mem_nhds hxU)
  have hf_diff : ∀ᶠ t in nhds (0 : ℂ), DifferentiableAt ℂ f t :=
    hmem_ev.mono fun t ht ↦ (hφ.differentiableAt (hU.mem_nhds ht)).comp t
      (differentiable_update x i₀ t)
  have hf_an : AnalyticAt ℂ f 0 :=
    Complex.analyticAt_iff_eventually_differentiableAt.mpr hf_diff
  let ζu : ℂˣ := ComplexReflectionGroup.primRootUnits r
  let ζ : ℂ := ComplexReflectionGroup.primRootComplex r
  have hprim : IsPrimitiveRoot ζ r := ComplexReflectionGroup.isPrimitiveRoot_primRootComplex
    (by omega)
  have hprim_u : IsPrimitiveRoot ζu r := ComplexReflectionGroup.isPrimitiveRoot_primRootUnits
    (by omega)
  let u : rootsOfUnity r ℂ := ⟨ζu, (mem_rootsOfUnity r ζu).mpr hprim_u.pow_eq_one⟩
  have hev : (fun t ↦ f (ζ * t)) =ᶠ[nhds 0] f := by
    refine hmem_ev.mono fun t ht ↦ ?_
    have hcoord : Function.update x i₀ (ζ * t) =
        ComplexReflectionGroup.coordScaleLinearEquiv i₀ (u : ℂˣ) (Function.update x i₀ t) := by
      ext j
      by_cases hj : j = i₀
      · subst hj
        simp [ComplexReflectionGroup.coordScaleLinearEquiv_apply, u, ζu, ζ]
      · simp [hj, ComplexReflectionGroup.coordScaleLinearEquiv_apply]
    dsimp only [f]
    rw [hcoord]
    exact hinv u (Function.update x i₀ t) ht
  have hiter_eq : ζ ^ m * iteratedDeriv m f 0 = iteratedDeriv m f 0 := by
    rw [← iteratedDeriv_comp_const_mul_zero hf_an m ζ, hev.iteratedDeriv_eq m]
  have hpow_ne : ζ ^ m ≠ 1 := mt (hprim.pow_eq_one_iff_dvd m).mp hm
  have hmul : (1 - ζ ^ m) * iteratedDeriv m f 0 = 0 := by linear_combination -hiter_eq
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr (Ne.symm hpow_ne))

end StabilizerTaylorVanishing

section HolomorphicExtensionOrigin

/-- Canonical extension of $\Delta_{i_0} \varphi$ across $\{x_{i_0} = 0\}$, agreeing with
`deltaOp r i₀ φ` off $\{x_{i_0} = 0\}$ and taking the value
$(r!)^{-1} \partial_{x_{i_0}}^r \varphi(x)$ on $\{x_{i_0} = 0\}$. -/
noncomputable def deltaOpOriginExt (r : ℕ) {n : ℕ} (i₀ : Fin n)
    (φ : (Fin n → ℂ) → ℂ) (x : Fin n → ℂ) : ℂ :=
  if x i₀ ≠ 0 then deltaOp r i₀ φ x
  else (r.factorial : ℂ)⁻¹ * iteratedPartialDeriv i₀ r φ x

theorem deltaOpOriginExt_def (r : ℕ) {n : ℕ} (i₀ : Fin n) (φ : (Fin n → ℂ) → ℂ)
    (x : Fin n → ℂ) :
    deltaOpOriginExt r i₀ φ x =
      if x i₀ ≠ 0 then deltaOp r i₀ φ x
      else (r.factorial : ℂ)⁻¹ * iteratedPartialDeriv i₀ r φ x := rfl

@[simp]
theorem deltaOpOriginExt_of_ne_zero {r n : ℕ} {i₀ : Fin n} {φ : (Fin n → ℂ) → ℂ}
    {x : Fin n → ℂ} (hx : x i₀ ≠ 0) :
    deltaOpOriginExt r i₀ φ x = deltaOp r i₀ φ x := by
  simp [deltaOpOriginExt, hx]

@[simp]
theorem deltaOpOriginExt_of_eq_zero {r n : ℕ} {i₀ : Fin n} {φ : (Fin n → ℂ) → ℂ}
    {x : Fin n → ℂ} (hx : x i₀ = 0) :
    deltaOpOriginExt r i₀ φ x = (r.factorial : ℂ)⁻¹ * iteratedPartialDeriv i₀ r φ x := by
  simp [deltaOpOriginExt, hx]

private lemma analyticAt_deltaOpOriginExt_of_ne_zero {r n : ℕ} (hr : 1 ≤ r) (i₀ : Fin n)
    {U : Set (Fin n → ℂ)} (hU : IsOpen U) {φ : (Fin n → ℂ) → ℂ}
    (hφ : DifferentiableOn ℂ φ U) {p : Fin n → ℂ} (hpU : p ∈ U) (hp0 : p i₀ ≠ 0) :
    AnalyticAt ℂ (deltaOpOriginExt r i₀ φ) p := by
  let W : Set (Fin n → ℂ) := U ∩ {x : Fin n → ℂ | x i₀ ≠ 0}
  have hW_open : IsOpen W :=
    hU.inter (isClosed_eq (continuous_apply i₀) continuous_const).isOpen_compl
  have hpW : p ∈ W := ⟨hpU, hp0⟩
  let g : (Fin n → ℂ) → ℂ := fun x ↦ ((r : ℂ) * x i₀ ^ (r - 1))⁻¹ * partialDeriv i₀ φ x
  have hg_diff : DifferentiableOn ℂ g W := fun x hx ↦ by
    have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hden_ne : (r : ℂ) * x i₀ ^ (r - 1) ≠ 0 :=
      mul_ne_zero hr0 (pow_ne_zero _ hx.2)
    have hden_diff : DifferentiableAt ℂ (fun y : Fin n → ℂ ↦ (r : ℂ) * y i₀ ^ (r - 1)) x :=
      (differentiableAt_const _).mul ((differentiableAt_apply i₀ x).pow (r - 1))
    have hpd_diff : DifferentiableAt ℂ (partialDeriv i₀ φ) x :=
      (differentiableOn_partialDeriv i₀ hU hφ).differentiableAt (hU.mem_nhds hx.1)
    exact ((hden_diff.inv hden_ne).mul hpd_diff).differentiableWithinAt
  have hg_an : AnalyticAt ℂ g p :=
    hg_diff.analyticAt_of_finiteDimensional (hW_open.mem_nhds hpW)
  refine hg_an.congr (Filter.eventually_of_mem (hW_open.mem_nhds hpW) fun x hx ↦ ?_)
  dsimp only [g]
  rw [deltaOpOriginExt_of_ne_zero hx.2, deltaOp_def]

private lemma analyticAt_deltaOpOriginExt_of_eq_zero {r n : ℕ} (hr : 1 ≤ r) (i₀ : Fin n)
    {U : Set (Fin n → ℂ)} (hU : IsOpen U) {φ : (Fin n → ℂ) → ℂ}
    (hφ : DifferentiableOn ℂ φ U)
    (hinv : ∀ u : rootsOfUnity r ℂ, ∀ x ∈ U,
      φ (ComplexReflectionGroup.coordScaleLinearEquiv i₀ (u : ℂˣ) x) = φ x)
    {p : Fin n → ℂ} (hpU : p ∈ U) (hp0 : p i₀ = 0) :
    AnalyticAt ℂ (deltaOpOriginExt r i₀ φ) p := by
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.mp hU p hpU
  let ρ : ℝ := δ / 2
  have hρ_pos : 0 < ρ := half_pos hδ
  have hρ_lt : ρ < δ := half_lt_self hδ
  let W : Set (Fin n → ℂ) := Metric.ball p ρ
  have hW_open : IsOpen W := Metric.isOpen_ball
  have hpW : p ∈ W := Metric.mem_ball_self hρ_pos
  have hupd_mem : ∀ x ∈ W, ∀ t ∈ Metric.ball (0 : ℂ) δ, Function.update x i₀ t ∈ U := by
    intro x hxW t ht
    refine hδU ((ball_pi p hδ).symm ▸ fun j _ ↦ ?_)
    by_cases hj : j = i₀
    · subst hj
      simpa only [Function.update_self, hp0] using ht
    · simp only [Function.update_of_ne hj]
      exact lt_of_le_of_lt (dist_le_pi_dist x p j) (lt_trans (Metric.mem_ball.mp hxW) hρ_lt)
  let F : (Fin n → ℂ) × ℂ → ℂ := fun q ↦
    ((r : ℂ) * q.2 ^ (r - 1))⁻¹ * (q.2 - q.1 i₀)⁻¹ *
      partialDeriv i₀ φ (Function.update q.1 i₀ q.2)
  have hF_an : ∀ w ∈ Metric.sphere (0 : ℂ) |ρ|, AnalyticAt ℂ F (p, w) := by
    intro w hw
    have hw_norm : ‖w‖ = ρ := by
      simpa only [abs_of_pos hρ_pos, mem_sphere_zero_iff_norm] using hw
    have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw_norm]; exact hρ_pos.ne')
    have hden1_ne : (r : ℂ) * w ^ (r - 1) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero _ hw_ne)
    have hden2_ne : w - p i₀ ≠ 0 := by simpa only [hp0, sub_zero] using hw_ne
    have hden1_an : AnalyticAt ℂ (fun q : (Fin n → ℂ) × ℂ ↦ ((r : ℂ) * q.2 ^ (r - 1))⁻¹)
        (p, w) := by
      have hdiff : DifferentiableOn ℂ (fun q : (Fin n → ℂ) × ℂ ↦ (r : ℂ) * q.2 ^ (r - 1))
          Set.univ := fun q _ ↦
        ((differentiableAt_const _).mul (differentiableAt_snd.pow (r - 1))).differentiableWithinAt
      exact (hdiff.analyticAt_of_finiteDimensional Filter.univ_mem).inv hden1_ne
    have hden2_an : AnalyticAt ℂ (fun q : (Fin n → ℂ) × ℂ ↦ (q.2 - q.1 i₀)⁻¹) (p, w) := by
      have hdiff : DifferentiableOn ℂ (fun q : (Fin n → ℂ) × ℂ ↦ q.2 - q.1 i₀) Set.univ :=
        fun q _ ↦ (by fun_prop :
          DifferentiableAt ℂ (fun q : (Fin n → ℂ) × ℂ ↦ q.2 - q.1 i₀) q).differentiableWithinAt
      exact (hdiff.analyticAt_of_finiteDimensional Filter.univ_mem).inv hden2_ne
    have hpd_on : AnalyticOnNhd ℂ (partialDeriv i₀ φ) U :=
      (differentiableOn_partialDeriv i₀ hU hφ).analyticOnNhd_of_finiteDimensional hU
    have hw_ball : w ∈ Metric.ball (0 : ℂ) δ := by
      rw [Metric.mem_ball, dist_zero_right, hw_norm]
      exact hρ_lt
    have hupd_an : AnalyticAt ℂ (fun q : (Fin n → ℂ) × ℂ ↦ Function.update q.1 i₀ q.2) (p, w) :=
      (differentiable_update_prod i₀).differentiableOn.analyticAt_of_finiteDimensional
        Filter.univ_mem
    have hpd_an : AnalyticAt ℂ
        (fun q : (Fin n → ℂ) × ℂ ↦ partialDeriv i₀ φ (Function.update q.1 i₀ q.2)) (p, w) := by
      change AnalyticAt ℂ
        (partialDeriv i₀ φ ∘ fun q : (Fin n → ℂ) × ℂ ↦ Function.update q.1 i₀ q.2) (p, w)
      exact AnalyticAt.comp (hpd_on _ (hupd_mem p hpW w hw_ball)) hupd_an
    exact (hden1_an.mul hden2_an).mul hpd_an
  let Iρ : (Fin n → ℂ) → ℂ := fun x ↦
    (2 * Real.pi * Complex.I : ℂ)⁻¹ * ∮ w in C(0, ρ), F (x, w)
  have hIρ_an : AnalyticAt ℂ Iρ p :=
    analyticAt_const.mul (TauCeti.analyticAt_circleIntegral hF_an)
  have hIρ_eq : ∀ x ∈ W, deltaOpOriginExt r i₀ φ x = Iρ x := by
    intro x hxW
    let y₀ : Fin n → ℂ := Function.update x i₀ 0
    have hy₀U : y₀ ∈ U := hupd_mem x hxW 0 (Metric.mem_ball_self hδ)
    have hy₀_self : y₀ i₀ = 0 := Function.update_self i₀ 0 x
    have hupd_y₀ : ∀ t : ℂ, Function.update y₀ i₀ t = Function.update x i₀ t := fun t ↦ by
      ext j
      by_cases hj : j = i₀
      · subst hj; simp [y₀]
      · simp [hj, y₀]
    let f : ℂ → ℂ := fun t ↦ φ (Function.update x i₀ t)
    let h : ℂ → ℂ := fun t ↦ partialDeriv i₀ φ (Function.update x i₀ t)
    have hh_eq_deriv : h = deriv f := by
      ext t
      dsimp only [h, f]
      rw [partialDeriv_def, Function.update_self]
      congr 1
      ext s
      rw [Function.update_idem]
    have hh_diff : DifferentiableOn ℂ h (Metric.ball 0 δ) := fun t ht ↦ by
      have htU : Function.update x i₀ t ∈ U := hupd_mem x hxW t ht
      have hpd := (differentiableOn_partialDeriv i₀ hU hφ).differentiableAt (hU.mem_nhds htU)
      exact (hpd.comp t (differentiable_update x i₀ t)).differentiableWithinAt
    have hh0 : AnalyticAt ℂ h 0 := hh_diff.analyticAt (Metric.ball_mem_nhds 0 hδ)
    have hh_vanish : ∀ k < r - 1, iteratedDeriv k h 0 = 0 := fun k hk ↦ by
      rw [hh_eq_deriv, ← iteratedDeriv_succ']
      have h_it : iteratedDeriv (k + 1) f 0 = iteratedPartialDeriv i₀ (k + 1) φ y₀ := by
        rw [iteratedPartialDeriv_eq_iteratedDeriv, hy₀_self]
        simp only [f, hupd_y₀]
      rw [h_it]
      exact iteratedPartialDeriv_eq_zero_of_stabilizer_invariant hr i₀ hU hφ hinv hy₀U hy₀_self
        (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos k) (by omega))
    obtain ⟨G, hGa, hG_eq⟩ := hh0.exists_eq_sum_add_pow_mul (r - 1)
    have hh_fact : ∀ t : ℂ, h t = t ^ (r - 1) * G t := fun t ↦ by
      have hsum0 : (∑ k ∈ Finset.range (r - 1),
          (t ^ k / (k.factorial : ℂ)) • iteratedDeriv k h 0) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        rw [hh_vanish k (Finset.mem_range.mp hk), smul_zero]
      have ht := hG_eq t
      rw [hsum0, zero_add, smul_eq_mul] at ht
      exact ht
    have hr_eq : iteratedPartialDeriv i₀ r φ y₀ = ((r - 1).factorial : ℂ) * G 0 := by
      have hr1 : r = (r - 1) + 1 := by omega
      have hf_y₀ : (fun t ↦ φ (Function.update y₀ i₀ t)) = f :=
        funext fun t ↦ by simp only [f, hupd_y₀]
      have h_it : iteratedPartialDeriv i₀ r φ y₀ = iteratedDeriv (r - 1) h 0 := by
        rw [iteratedPartialDeriv_eq_iteratedDeriv, hy₀_self, hf_y₀, hr1, iteratedDeriv_succ',
          ← hh_eq_deriv, Nat.add_sub_cancel]
      rw [h_it]
      have hfun : h = (fun t : ℂ ↦ t ^ (r - 1)) * G := funext hh_fact
      rw [hfun, iteratedDeriv_mul (by fun_prop) hGa.contDiffAt, hr1.symm]
      rw [Finset.sum_eq_single (r - 1)]
      · simp only [Nat.choose_self, Nat.cast_one, one_mul, tsub_self, iteratedDeriv_zero,
          iteratedDeriv_fun_pow_zero, ↓reduceIte]
      · intro j _ hj
        simp only [iteratedDeriv_fun_pow_zero, hj, ↓reduceIte, Nat.cast_zero, mul_zero, zero_mul]
      · intro hnot
        exact absurd (Finset.mem_range.mpr (by omega)) hnot
    let q : ℂ → ℂ := fun t ↦
      if t ≠ 0 then ((r : ℂ) * t ^ (r - 1))⁻¹ * h t
      else (r.factorial : ℂ)⁻¹ * iteratedPartialDeriv i₀ r φ y₀
    have hq_eq_G : q = fun t ↦ (r : ℂ)⁻¹ * G t := by
      ext t
      by_cases ht : t = 0
      · simp only [q, ht, ne_eq, not_true_eq_false, ↓reduceIte, hr_eq]
        have hfac0 : ((r - 1).factorial : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hfac_eq : (r.factorial : ℂ) = (r : ℂ) * ((r - 1).factorial : ℂ) := by
          exact_mod_cast (Nat.mul_factorial_pred (by omega : r ≠ 0)).symm
        rw [hfac_eq, mul_inv, mul_assoc, ← mul_assoc ((r - 1).factorial : ℂ)⁻¹,
          inv_mul_cancel₀ hfac0, one_mul]
      · simp only [q, ht, ne_eq, not_false_eq_true, ↓reduceIte, hh_fact t]
        have hpow_ne : t ^ (r - 1) ≠ 0 := pow_ne_zero _ ht
        field_simp [hpow_ne]
    have hq_diff : DifferentiableOn ℂ q (Metric.ball 0 δ) := fun t ht ↦ by
      by_cases ht0 : t = 0
      · subst ht0
        have hq_an : AnalyticAt ℂ q 0 := hq_eq_G ▸ (analyticAt_const.mul hGa)
        exact hq_an.differentiableAt.differentiableWithinAt
      · let U' : Set ℂ := Metric.ball 0 δ ∩ {s : ℂ | s ≠ 0}
        have hU'_open : IsOpen U' := Metric.isOpen_ball.inter isOpen_ne
        have hev_q : q =ᶠ[nhds t] fun s ↦ ((r : ℂ) * s ^ (r - 1))⁻¹ * h s :=
          Filter.eventually_of_mem (hU'_open.mem_nhds ⟨ht, ht0⟩) fun s hs ↦ by
            have hs0 : s ≠ 0 := hs.2
            simp only [q, hs0, ne_eq, not_false_eq_true, ↓reduceIte]
        have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hden_ne : (r : ℂ) * t ^ (r - 1) ≠ 0 := mul_ne_zero hr0 (pow_ne_zero _ ht0)
        have hden_diff : DifferentiableAt ℂ (fun s : ℂ ↦ (r : ℂ) * s ^ (r - 1)) t :=
          (differentiableAt_const _).mul (differentiableAt_id.pow (r - 1))
        have hh_at : DifferentiableAt ℂ h t :=
          hh_diff.differentiableAt (Metric.isOpen_ball.mem_nhds ht)
        have hprod_diff : DifferentiableAt ℂ (fun s ↦ ((r : ℂ) * s ^ (r - 1))⁻¹ * h s) t :=
          (hden_diff.inv hden_ne).mul hh_at
        exact (hprod_diff.congr_of_eventuallyEq hev_q).differentiableWithinAt
    have hxi₀_ball : x i₀ ∈ Metric.ball (0 : ℂ) ρ := by
      rw [Metric.mem_ball, dist_zero_right, ← sub_zero (x i₀), ← hp0, ← dist_eq_norm]
      exact lt_of_le_of_lt (dist_le_pi_dist x p i₀) (Metric.mem_ball.mp hxW)
    have hci := (hq_diff.mono (Metric.closedBall_subset_ball hρ_lt)).circleIntegral_sub_inv_smul
      hxi₀_ball
    have hcongr : (∮ w in C(0, ρ), (w - x i₀)⁻¹ • q w) = ∮ w in C(0, ρ), F (x, w) := by
      refine circleIntegral.integral_congr hρ_pos.le fun w hw ↦ ?_
      have hw_ne : w ≠ 0 := by
        rw [mem_sphere_zero_iff_norm] at hw
        exact norm_ne_zero_iff.mp (by rw [hw]; exact hρ_pos.ne')
      have hqw : q w = ((r : ℂ) * w ^ (r - 1))⁻¹ * h w := by simp [q, hw_ne]
      dsimp only [F, h]
      rw [smul_eq_mul, hqw]
      ring
    rw [hcongr, smul_eq_mul] at hci
    have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hIρ_q : Iρ x = q (x i₀) := by
      dsimp only [Iρ]
      rw [hci, ← mul_assoc, inv_mul_cancel₀ h2piI, one_mul]
    rw [hIρ_q]
    by_cases hx0 : x i₀ = 0
    · have hy₀_eq : y₀ = x := by dsimp only [y₀]; rw [← hx0, Function.update_eq_self]
      rw [deltaOpOriginExt_of_eq_zero hx0]
      simp only [q, hx0, ne_eq, not_true_eq_false, ↓reduceIte, hy₀_eq]
    · rw [deltaOpOriginExt_of_ne_zero hx0, deltaOp_def]
      simp only [q, hx0, ne_eq, not_false_eq_true, ↓reduceIte, h, Function.update_eq_self]
  exact hIρ_an.congr (Filter.eventually_of_mem (hW_open.mem_nhds hpW)
    fun x hxW ↦ (hIρ_eq x hxW).symm)

/-- Open-set origin resolution theorem: for $1 \le r$ and $\varphi$ holomorphic on an open set
$U \subseteq \mathbb{C}^n$ invariant under the coordinate stabilizer
$\{t_{i_0}^{(u)} : u \in \mu_r(\mathbb{C})\}$ on $U$, `deltaOpOriginExt r i₀ φ` is analytic on
$U$, agrees with `deltaOp r i₀ φ` on $\{x \in U \mid x_{i_0} \neq 0\}$, and equals
$(r!)^{-1} \partial_{x_{i_0}}^r \varphi(x)$ whenever $x \in U$ and $x_{i_0} = 0$, while
$\partial_{x_{i_0}}^m \varphi(x) = 0$ for all $1 \le m < r$. -/
theorem resolution_deltaOp_origin_of_open {r n : ℕ} (hr : 1 ≤ r) (i₀ : Fin n)
    {U : Set (Fin n → ℂ)} (hU : IsOpen U) {φ : (Fin n → ℂ) → ℂ}
    (hφ : DifferentiableOn ℂ φ U)
    (hinv : ∀ u : rootsOfUnity r ℂ, ∀ x ∈ U,
      φ (ComplexReflectionGroup.coordScaleLinearEquiv i₀ (u : ℂˣ) x) = φ x) :
    (∀ x ∈ U, x i₀ = 0 → ∀ m, 1 ≤ m → m < r → iteratedPartialDeriv i₀ m φ x = 0) ∧
    AnalyticOnNhd ℂ (deltaOpOriginExt r i₀ φ) U ∧
    (∀ x ∈ U, x i₀ ≠ 0 → deltaOpOriginExt r i₀ φ x = deltaOp r i₀ φ x) ∧
    (∀ x ∈ U, x i₀ = 0 →
      deltaOpOriginExt r i₀ φ x = (r.factorial : ℂ)⁻¹ * iteratedPartialDeriv i₀ r φ x) := by
  refine ⟨?_, ?_, fun _ _ hx ↦ deltaOpOriginExt_of_ne_zero hx,
    fun _ _ hx ↦ deltaOpOriginExt_of_eq_zero hx⟩
  · intro x hxU hxi₀ m hm1 hmr
    exact iteratedPartialDeriv_eq_zero_of_stabilizer_invariant hr i₀ hU hφ hinv hxU hxi₀
      (Nat.not_dvd_of_pos_of_lt hm1 hmr)
  · intro p hpU
    by_cases hp0 : p i₀ = 0
    · exact analyticAt_deltaOpOriginExt_of_eq_zero hr i₀ hU hφ hinv hpU hp0
    · exact analyticAt_deltaOpOriginExt_of_ne_zero hr i₀ hU hφ hpU hp0

/-- Resolution of $\Delta_{i_0}$ at the origin: let $1 \le r$, $x^0 \in \mathbb{C}^n$ with
$x_{i_0}^0 = 0$, $U = \prod_i B(x_i^0, R_i)$ an open polydisc neighborhood of $x^0$ (with
$R_i > 0$), and $\varphi$ holomorphic on $U$ and invariant on $U$ under
$\{t_{i_0}^{(u)} : u \in \mu_r(\mathbb{C})\}$. Then $\partial_{x_{i_0}}^m \varphi(x^0) = 0$
for $1 \le m < r$, and `deltaOpOriginExt r i₀ φ` is analytic on $U$, agrees with
`deltaOp r i₀ φ` on $\{x \in U \mid x_{i_0} \neq 0\}$, and satisfies
`deltaOpOriginExt r i₀ φ x₀ = (r!)⁻¹ * iteratedPartialDeriv i₀ r φ x₀`. -/
theorem resolution_deltaOp_origin {r n : ℕ} (hr : 1 ≤ r) (i₀ : Fin n)
    {x₀ : Fin n → ℂ} (hx₀ : x₀ i₀ = 0) {R : Fin n → ℝ} (hR : ∀ i, 0 < R i)
    {φ : (Fin n → ℂ) → ℂ}
    (hφ : DifferentiableOn ℂ φ (Set.univ.pi fun i ↦ Metric.ball (x₀ i) (R i)))
    (hinv : ∀ u : rootsOfUnity r ℂ,
      ∀ x ∈ (Set.univ.pi fun i ↦ Metric.ball (x₀ i) (R i)),
        φ (ComplexReflectionGroup.coordScaleLinearEquiv i₀ (u : ℂˣ) x) = φ x) :
    let U := Set.univ.pi fun i ↦ Metric.ball (x₀ i) (R i)
    (∀ m, 1 ≤ m → m < r → iteratedPartialDeriv i₀ m φ x₀ = 0) ∧
    AnalyticOnNhd ℂ (deltaOpOriginExt r i₀ φ) U ∧
    (∀ x ∈ U, x i₀ ≠ 0 → deltaOpOriginExt r i₀ φ x = deltaOp r i₀ φ x) ∧
    deltaOpOriginExt r i₀ φ x₀ = (r.factorial : ℂ)⁻¹ * iteratedPartialDeriv i₀ r φ x₀ := by
  let U : Set (Fin n → ℂ) := Set.univ.pi fun i ↦ Metric.ball (x₀ i) (R i)
  have hU_open : IsOpen U := isOpen_set_pi Set.finite_univ fun i _ ↦ Metric.isOpen_ball
  have hx₀U : x₀ ∈ U := fun i _ ↦ Metric.mem_ball_self (hR i)
  obtain ⟨hvan, han, hne, heq⟩ := resolution_deltaOp_origin_of_open hr i₀ hU_open hφ hinv
  exact ⟨hvan x₀ hx₀U hx₀, han, hne, heq x₀ hx₀U hx₀⟩

private lemma eq_at_of_continuousAt_of_eqOn_ne_zero {n : ℕ} (i₀ : Fin n)
    {U : Set (Fin n → ℂ)} (hU : IsOpen U) {x : Fin n → ℂ} (hx : x ∈ U)
    {f g : (Fin n → ℂ) → ℂ} (hf : ContinuousAt f x) (hg : ContinuousAt g x)
    (heq : ∀ y ∈ U, y i₀ ≠ 0 → f y = g y) : f x = g x := by
  by_cases hxi : x i₀ = 0
  · let z : ℕ → (Fin n → ℂ) := fun m ↦ Function.update x i₀ (1 / ((m : ℂ) + 1))
    have hz_tendsto : Filter.Tendsto z Filter.atTop (nhds x) := by
      have hupd : Function.update x i₀ 0 = x := by rw [← hxi, Function.update_eq_self]
      rw [← hupd]
      exact (continuousAt_update x i₀ 0).tendsto.comp
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ))
    have hz_mem : ∀ᶠ m in Filter.atTop, z m ∈ U := hz_tendsto.eventually (hU.mem_nhds hx)
    have hz_eq : ∀ᶠ m in Filter.atTop, f (z m) = g (z m) :=
      hz_mem.mono fun m hm ↦ heq (z m) hm (by
        simp [z, Function.update_self, Nat.cast_add_one_ne_zero])
    exact tendsto_nhds_unique (hf.tendsto.comp hz_tendsto)
      ((hg.tendsto.comp hz_tendsto).congr' (hz_eq.mono fun _ h ↦ h.symm))
  · exact heq x hx hxi

/-- Uniqueness of continuous (in particular holomorphic) extension of $\Delta_{i_0} \varphi$ at
any point $x^0$ of an open set $U \subseteq \mathbb{C}^n$: any function $\psi$ continuous at $x^0$
that agrees with `deltaOp r i₀ φ` on $\{x \in U \mid x_{i_0} \neq 0\}$ satisfies
$\psi(x^0) = \mathrm{deltaOpOriginExt}\ r\ i_0\ \varphi\ x^0$ (and hence equals
$(r!)^{-1} \partial_{x_{i_0}}^r \varphi(x^0)$ when $x_{i_0}^0 = 0$). -/
theorem resolution_deltaOp_origin_unique {r n : ℕ} (hr : 1 ≤ r) (i₀ : Fin n)
    {U : Set (Fin n → ℂ)} (hU : IsOpen U) {x₀ : Fin n → ℂ} (hx₀U : x₀ ∈ U)
    {φ ψ : (Fin n → ℂ) → ℂ} (hφ : DifferentiableOn ℂ φ U)
    (hinv : ∀ u : rootsOfUnity r ℂ, ∀ x ∈ U,
      φ (ComplexReflectionGroup.coordScaleLinearEquiv i₀ (u : ℂˣ) x) = φ x)
    (hψ_cont : ContinuousAt ψ x₀)
    (hψ_eq : ∀ x ∈ U, x i₀ ≠ 0 → ψ x = deltaOp r i₀ φ x) :
    ψ x₀ = deltaOpOriginExt r i₀ φ x₀ := by
  obtain ⟨_, han, hne, _⟩ := resolution_deltaOp_origin_of_open hr i₀ hU hφ hinv
  exact eq_at_of_continuousAt_of_eqOn_ne_zero i₀ hU hx₀U hψ_cont (han x₀ hx₀U).continuousAt
    fun y hyU hy0 ↦ (hψ_eq y hyU hy0).trans (hne y hyU hy0).symm

/-- Invariant formulation of origin resolution: any holomorphic $G(r, n)$-invariant function
$\varphi$ on an open neighborhood $V$ of $x^0$ ($x_{i_0}^0 = 0$) admits a stabilizer-stable open
polydisc $U \subseteq V$ centered at $x^0$ on which `resolution_deltaOp_origin` holds. -/
theorem resolution_deltaOp_origin_of_grnInvariant {r n : ℕ} (hr : 1 ≤ r) (i₀ : Fin n)
    {V : Set (Fin n → ℂ)} (hV : IsOpen V) {x₀ : Fin n → ℂ} (hx₀V : x₀ ∈ V)
    (hx₀ : x₀ i₀ = 0) {φ : (Fin n → ℂ) → ℂ} (hφ : DifferentiableOn ℂ φ V)
    (hinv : ∀ g ∈ ComplexReflectionGroup.imprimitiveGroupG1 ℂ (Fin n) r,
      ∀ x ∈ V, φ (g x) = φ x) :
    ∃ R : Fin n → ℝ, (∀ i, 0 < R i) ∧
      let U := Set.univ.pi fun i ↦ Metric.ball (x₀ i) (R i)
      U ⊆ V ∧
      (∀ u : rootsOfUnity r ℂ,
        Set.MapsTo (ComplexReflectionGroup.coordScaleLinearEquiv i₀ (u : ℂˣ)) U U) ∧
      (∀ m, 1 ≤ m → m < r → iteratedPartialDeriv i₀ m φ x₀ = 0) ∧
      AnalyticOnNhd ℂ (deltaOpOriginExt r i₀ φ) U ∧
      (∀ x ∈ U, x i₀ ≠ 0 → deltaOpOriginExt r i₀ φ x = deltaOp r i₀ φ x) ∧
      deltaOpOriginExt r i₀ φ x₀ = (r.factorial : ℂ)⁻¹ * iteratedPartialDeriv i₀ r φ x₀ := by
  obtain ⟨δ, hδ, hδV⟩ := Metric.isOpen_iff.mp hV x₀ hx₀V
  refine ⟨fun _ ↦ δ, fun _ ↦ hδ, ?_⟩
  let U : Set (Fin n → ℂ) := Set.univ.pi fun i ↦ Metric.ball (x₀ i) δ
  have hUV : U ⊆ V := by
    simpa only [U, ← ball_pi x₀ hδ] using hδV
  have hstab : ∀ u : rootsOfUnity r ℂ,
      Set.MapsTo (ComplexReflectionGroup.coordScaleLinearEquiv i₀ (u : ℂˣ)) U U :=
    fun u ↦ polydisc_stable_coordScale hr i₀ hx₀ (fun _ ↦ δ) u
  have hinv_U : ∀ u : rootsOfUnity r ℂ, ∀ x ∈ U,
      φ (ComplexReflectionGroup.coordScaleLinearEquiv i₀ (u : ℂˣ) x) = φ x :=
    fun u x hxU ↦ hinv _ (coordScale_mem_imprimitiveGroupG1 i₀ u) x (hUV hxU)
  obtain ⟨hvan, han, hne, heq⟩ :=
    resolution_deltaOp_origin hr i₀ hx₀ (fun _ ↦ hδ) (hφ.mono hUV) hinv_U
  exact ⟨hUV, hstab, hvan, han, hne, heq⟩

/-- Global resolution on $\widetilde{\Omega}$: if $\varphi$ is holomorphic and
$G(r, n)$-invariant on `extendedDomain n`, then `deltaOpOriginExt r i₀ φ` is analytic on all of
`extendedDomain n`, agrees with `deltaOp r i₀ φ` on
$\{x \in \widetilde{\Omega} \mid x_{i_0} \neq 0\}$ (in particular on `regularDomain n`), and equals
$(r!)^{-1} \partial_{x_{i_0}}^r \varphi(x)$ at any $x \in \widetilde{\Omega}$ with $x_{i_0} = 0$. -/
theorem resolution_deltaOp_origin_extendedDomain {r n : ℕ} (hr : 1 ≤ r) (i₀ : Fin n)
    {φ : (Fin n → ℂ) → ℂ} (hφ : DifferentiableOn ℂ φ (extendedDomain n))
    (hinv : ∀ g ∈ ComplexReflectionGroup.imprimitiveGroupG1 ℂ (Fin n) r,
      ∀ x ∈ extendedDomain n, φ (g x) = φ x) :
    AnalyticOnNhd ℂ (deltaOpOriginExt r i₀ φ) (extendedDomain n) ∧
    (∀ x ∈ extendedDomain n, x i₀ ≠ 0 → deltaOpOriginExt r i₀ φ x = deltaOp r i₀ φ x) ∧
    (∀ x ∈ extendedDomain n, x i₀ = 0 →
      deltaOpOriginExt r i₀ φ x = (r.factorial : ℂ)⁻¹ * iteratedPartialDeriv i₀ r φ x) := by
  have hinv_stab : ∀ u : rootsOfUnity r ℂ, ∀ x ∈ extendedDomain n,
      φ (ComplexReflectionGroup.coordScaleLinearEquiv i₀ (u : ℂˣ) x) = φ x :=
    fun u x hx ↦ hinv _ (coordScale_mem_imprimitiveGroupG1 i₀ u) x hx
  obtain ⟨_, han, hne, heq⟩ :=
    resolution_deltaOp_origin_of_open hr i₀ (isOpen_extendedDomain n) hφ hinv_stab
  exact ⟨han, hne, heq⟩

end HolomorphicExtensionOrigin

section LeibnizAtOrigin

/-- Leibniz rule at the origin: for $1 \le r$ and $\varphi, \eta$ holomorphic on an open
neighborhood $U$ of $x^0$ and invariant on $U$ under $\{t_{i_0}^{(u)} : u \in \mu_r(\mathbb{C})\}$,
the extended operator `deltaOpOriginExt r i₀` satisfies the Leibniz rule at $x^0$. -/
theorem deltaOp_origin_leibniz {r n : ℕ} (hr : 1 ≤ r) (i₀ : Fin n)
    {U : Set (Fin n → ℂ)} (hU : IsOpen U) {x₀ : Fin n → ℂ} (hx₀U : x₀ ∈ U)
    {φ η : (Fin n → ℂ) → ℂ}
    (hφ : DifferentiableOn ℂ φ U) (hη : DifferentiableOn ℂ η U)
    (hφ_inv : ∀ u : rootsOfUnity r ℂ, ∀ x ∈ U,
      φ (ComplexReflectionGroup.coordScaleLinearEquiv i₀ (u : ℂˣ) x) = φ x)
    (hη_inv : ∀ u : rootsOfUnity r ℂ, ∀ x ∈ U,
      η (ComplexReflectionGroup.coordScaleLinearEquiv i₀ (u : ℂˣ) x) = η x) :
    deltaOpOriginExt r i₀ (fun x ↦ φ x * η x) x₀ =
      deltaOpOriginExt r i₀ φ x₀ * η x₀ + φ x₀ * deltaOpOriginExt r i₀ η x₀ := by
  have hφη_diff : DifferentiableOn ℂ (fun x ↦ φ x * η x) U := hφ.mul hη
  have hφη_inv : ∀ u : rootsOfUnity r ℂ, ∀ x ∈ U,
      (fun y ↦ φ y * η y) (ComplexReflectionGroup.coordScaleLinearEquiv i₀ (u : ℂˣ) x) =
        φ x * η x :=
    fun u x hx ↦ by dsimp only; rw [hφ_inv u x hx, hη_inv u x hx]
  obtain ⟨_, hφη_an, hφη_ne, _⟩ :=
    resolution_deltaOp_origin_of_open hr i₀ hU hφη_diff hφη_inv
  obtain ⟨_, hφ_an, hφ_ne, _⟩ := resolution_deltaOp_origin_of_open hr i₀ hU hφ hφ_inv
  obtain ⟨_, hη_an, hη_ne, _⟩ := resolution_deltaOp_origin_of_open hr i₀ hU hη hη_inv
  have hcont_lhs : ContinuousAt (deltaOpOriginExt r i₀ (fun x ↦ φ x * η x)) x₀ :=
    (hφη_an x₀ hx₀U).continuousAt
  have hcont_rhs : ContinuousAt
      (fun x ↦ deltaOpOriginExt r i₀ φ x * η x + φ x * deltaOpOriginExt r i₀ η x) x₀ :=
    ((hφ_an x₀ hx₀U).continuousAt.mul (hη.differentiableAt (hU.mem_nhds hx₀U)).continuousAt).add
      ((hφ.differentiableAt (hU.mem_nhds hx₀U)).continuousAt.mul (hη_an x₀ hx₀U).continuousAt)
  refine eq_at_of_continuousAt_of_eqOn_ne_zero i₀ hU hx₀U hcont_lhs hcont_rhs fun x hxU hxne ↦ ?_
  rw [hφη_ne x hxU hxne, hφ_ne x hxU hxne, hη_ne x hxU hxne]
  have hφ_line : DifferentiableAt ℂ (fun t ↦ φ (Function.update x i₀ t)) (x i₀) := by
    have hupd : Function.update x i₀ (x i₀) = x := Function.update_eq_self i₀ x
    exact (hφ.differentiableAt (by rw [hupd]; exact hU.mem_nhds hxU)).comp (x i₀)
      (differentiable_update x i₀ (x i₀))
  have hη_line : DifferentiableAt ℂ (fun t ↦ η (Function.update x i₀ t)) (x i₀) := by
    have hupd : Function.update x i₀ (x i₀) = x := Function.update_eq_self i₀ x
    exact (hη.differentiableAt (by rw [hupd]; exact hU.mem_nhds hxU)).comp (x i₀)
      (differentiable_update x i₀ (x i₀))
  exact deltaOp_mul i₀ hφ_line hη_line

/-- Invariant formulation of the origin Leibniz rule: for $1 \le r$ and $\varphi, \eta$
holomorphic and $G(r, n)$-invariant on an open neighborhood $U$ of $x^0$,
`deltaOpOriginExt r i₀` satisfies the Leibniz rule at $x^0$. -/
theorem deltaOp_origin_leibniz_of_grnInvariant {r n : ℕ} (hr : 1 ≤ r) (i₀ : Fin n)
    {U : Set (Fin n → ℂ)} (hU : IsOpen U) {x₀ : Fin n → ℂ} (hx₀U : x₀ ∈ U)
    {φ η : (Fin n → ℂ) → ℂ}
    (hφ : DifferentiableOn ℂ φ U) (hη : DifferentiableOn ℂ η U)
    (hφ_inv : ∀ g ∈ ComplexReflectionGroup.imprimitiveGroupG1 ℂ (Fin n) r,
      ∀ x ∈ U, φ (g x) = φ x)
    (hη_inv : ∀ g ∈ ComplexReflectionGroup.imprimitiveGroupG1 ℂ (Fin n) r,
      ∀ x ∈ U, η (g x) = η x) :
    deltaOpOriginExt r i₀ (fun x ↦ φ x * η x) x₀ =
      deltaOpOriginExt r i₀ φ x₀ * η x₀ + φ x₀ * deltaOpOriginExt r i₀ η x₀ :=
  deltaOp_origin_leibniz hr i₀ hU hx₀U hφ hη
    (fun u x hx ↦ hφ_inv _ (coordScale_mem_imprimitiveGroupG1 i₀ u) x hx)
    (fun u x hx ↦ hη_inv _ (coordScale_mem_imprimitiveGroupG1 i₀ u) x hx)

/-- Explicit $(r!)^{-1} \partial_{x_{i_0}}^r$-derivative form of the origin Leibniz rule at
$x^0$ with $x_{i_0}^0 = 0$. -/
theorem iteratedPartialDeriv_origin_leibniz {r n : ℕ} (hr : 1 ≤ r) (i₀ : Fin n)
    {U : Set (Fin n → ℂ)} (hU : IsOpen U) {x₀ : Fin n → ℂ} (hx₀U : x₀ ∈ U)
    (hx₀ : x₀ i₀ = 0) {φ η : (Fin n → ℂ) → ℂ}
    (hφ : DifferentiableOn ℂ φ U) (hη : DifferentiableOn ℂ η U)
    (hφ_inv : ∀ u : rootsOfUnity r ℂ, ∀ x ∈ U,
      φ (ComplexReflectionGroup.coordScaleLinearEquiv i₀ (u : ℂˣ) x) = φ x)
    (hη_inv : ∀ u : rootsOfUnity r ℂ, ∀ x ∈ U,
      η (ComplexReflectionGroup.coordScaleLinearEquiv i₀ (u : ℂˣ) x) = η x) :
    (r.factorial : ℂ)⁻¹ * iteratedPartialDeriv i₀ r (fun x ↦ φ x * η x) x₀ =
      ((r.factorial : ℂ)⁻¹ * iteratedPartialDeriv i₀ r φ x₀) * η x₀ +
        φ x₀ * ((r.factorial : ℂ)⁻¹ * iteratedPartialDeriv i₀ r η x₀) := by
  have h := deltaOp_origin_leibniz hr i₀ hU hx₀U hφ hη hφ_inv hη_inv
  simpa only [deltaOpOriginExt_of_eq_zero hx₀] using h

end LeibnizAtOrigin

end Papers.arxiv_2608_18139

end
