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

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Topology.Algebra.MvPolynomial
import TauCeti.Analysis.MvPolynomial.Jacobian

/-!
# Domains, Transferred Derivations, and the Transfer Principle

This module defines the regular, extended, and unramified domains $\Omega$, $\widetilde{\Omega}$,
$\Omega'$, and $Y'$, the coordinate partial derivatives $\partial_{x_i}$ and transferred
derivations $\Delta_i = \frac{1}{r x_i^{r-1}} \partial_{x_i}$, and proves the Transfer Lemma,
the direct verification for $\Delta_i^2$, and the general Transfer Principle on the inductive
operator class $\mathcal{L}$.

## Main declarations

- `regularDomain`, `extendedDomain`, `distinctPowDomain`, `distinctSnDomain`, `powVec`:
  domains $\Omega$, $\widetilde{\Omega}$, $\Omega'$, $Y'$ and the power map $x \mapsto x^r$.
- `partialDeriv`, `deltaOp`: coordinate partial derivative and $\Delta_i$.
- `transfer_lemma`, `deltaOp_sq_direct_verification`: Transfer Lemma and direct second-order
  verification.
- `TransferOp`, `TransferOp.evalY`, `TransferOp.evalX`, `TransferOp.swapSubgroup`,
  `transfer_principle`, `exists_transferOp_comp_swap_requires_subgroup_closure`: inductive operator
  class $\mathcal{L}$, its $x$-side transfer, the Transfer Principle, and the subgroup-closure
  witness.

## Source correspondence

- `manuscript.tex` (`arXiv:2608.18139`):
  - Section 1 (`\label{sec:intro}`): `regularDomain` ($\Omega$), `extendedDomain`
    ($\widetilde{\Omega}$).
  - Section 2 (`\label{lem:descent}` setup): `distinctPowDomain` ($\Omega'$), `distinctSnDomain`
    ($Y'$).
  - Section 3.2 (`\label{sec:transfert}`): `deltaOp` ($\Delta_i$),
    `transfer_lemma` (`\label{lem:transfert}`), `deltaOp_sq_direct_verification`
    (`\label{ex:delta2}`), `TransferOp` ($\mathcal{L}$), `transfer_principle`
    (`\label{prop:transfert}`), `exists_transferOp_comp_swap_requires_subgroup_closure`
    (`\label{rem:holomorphy}`).
-/

@[expose] public section

namespace Papers.arxiv_2608_18139

section DomainsAndPowerMap

/-- The regular domain $\Omega = \{x \in \mathbb{C}^n \mid \forall i, x_i \neq 0\}$. -/
def regularDomain (n : ℕ) : Set (Fin n → ℂ) :=
  {x | ∀ i, x i ≠ 0}

@[simp, grind =]
theorem mem_regularDomain_iff {n : ℕ} {x : Fin n → ℂ} :
    x ∈ regularDomain n ↔ ∀ i, x i ≠ 0 := Iff.rfl

/-- The regular domain $\Omega$ is open in $\mathbb{C}^n$. -/
theorem isOpen_regularDomain (n : ℕ) : IsOpen (regularDomain n) := by
  have heq : regularDomain n = ⋂ i : Fin n, {x : Fin n → ℂ | x i ≠ 0} := by
    ext x; simp [regularDomain]
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦
    (isClosed_eq (continuous_apply i) continuous_const).isOpen_compl

/-- The extended domain $\widetilde{\Omega} = \mathbb{C}^n \setminus \{x \mid \exists i \neq j,
x_i = x_j = 0\}$. -/
def extendedDomain (n : ℕ) : Set (Fin n → ℂ) :=
  {x | ∀ i j, i ≠ j → x i ≠ 0 ∨ x j ≠ 0}

@[simp, grind =]
theorem mem_extendedDomain_iff {n : ℕ} {x : Fin n → ℂ} :
    x ∈ extendedDomain n ↔ ∀ i j, i ≠ j → x i ≠ 0 ∨ x j ≠ 0 := Iff.rfl

/-- Characterization of $\widetilde{\Omega}$ as $\Omega \cup \{x \mid \exists! i, x_i = 0\}$. -/
theorem mem_extendedDomain_iff_regular_or_unique_zero {n : ℕ} {x : Fin n → ℂ} :
    x ∈ extendedDomain n ↔ x ∈ regularDomain n ∨ ∃! i, x i = 0 := by
  classical
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · by_cases hreg : x ∈ regularDomain n
    · exact Or.inl hreg
    · right
      simp only [mem_regularDomain_iff, not_forall, not_not] at hreg
      obtain ⟨i₀, hi₀⟩ := hreg
      refine ⟨i₀, hi₀, fun j hj ↦ ?_⟩
      by_contra hne
      rcases hx j i₀ hne with hj0 | hi0
      · exact hj0 hj
      · exact hi0 hi₀
  · rcases hx with hreg | ⟨i₀, _, hi₀⟩
    · intro i j _; exact Or.inl (hreg i)
    · intro i j hij
      by_cases hi : x i = 0
      · right; intro hj
        exact hij ((hi₀ i hi).trans (hi₀ j hj).symm)
      · exact Or.inl hi

/-- The unramified domain $\Omega' = \{x \in \Omega \mid \forall i \neq j, x_i^r \neq x_j^r\}$. -/
def distinctPowDomain (n r : ℕ) : Set (Fin n → ℂ) :=
  {x ∈ regularDomain n | ∀ i j, i ≠ j → x i ^ r ≠ x j ^ r}

@[simp, grind =]
theorem mem_distinctPowDomain_iff {n r : ℕ} {x : Fin n → ℂ} :
    x ∈ distinctPowDomain n r ↔ (∀ i, x i ≠ 0) ∧ ∀ i j, i ≠ j → x i ^ r ≠ x j ^ r :=
  Iff.rfl

/-- The domain $\Omega'$ is open in $\mathbb{C}^n$. -/
theorem isOpen_distinctPowDomain (n r : ℕ) : IsOpen (distinctPowDomain n r) := by
  have heq : distinctPowDomain n r =
      regularDomain n ∩ ⋂ p : {p : Fin n × Fin n // p.1 ≠ p.2},
        {x : Fin n → ℂ | x p.1.1 ^ r ≠ x p.1.2 ^ r} := by
    ext x
    simp only [mem_distinctPowDomain_iff, Set.mem_inter_iff, mem_regularDomain_iff,
      Set.mem_iInter, Subtype.forall, Prod.forall, Set.mem_ofPred_eq]
  rw [heq]
  refine (isOpen_regularDomain n).inter (isOpen_iInter_of_finite fun p ↦ ?_)
  exact (isClosed_eq ((continuous_apply p.1.1).pow r)
    ((continuous_apply p.1.2).pow r)).isOpen_compl

/-- The base domain $Y' = \{y \in \mathbb{C}^n \mid (\forall i, y_i \neq 0) \wedge
(\forall i \neq j, y_i \neq y_j)\}$. -/
def distinctSnDomain (n : ℕ) : Set (Fin n → ℂ) :=
  {y | (∀ i, y i ≠ 0) ∧ ∀ i j, i ≠ j → y i ≠ y j}

@[simp, grind =]
theorem mem_distinctSnDomain_iff {n : ℕ} {y : Fin n → ℂ} :
    y ∈ distinctSnDomain n ↔ (∀ i, y i ≠ 0) ∧ ∀ i j, i ≠ j → y i ≠ y j :=
  Iff.rfl

/-- The domain $Y'$ equals `distinctPowDomain n 1` and is open in $\mathbb{C}^n$. -/
theorem distinctSnDomain_eq_distinctPowDomain_one (n : ℕ) :
    distinctSnDomain n = distinctPowDomain n 1 := by
  ext y; simp [distinctSnDomain, distinctPowDomain]

theorem isOpen_distinctSnDomain (n : ℕ) : IsOpen (distinctSnDomain n) :=
  distinctSnDomain_eq_distinctPowDomain_one n ▸ isOpen_distinctPowDomain n 1

/-- The coordinatewise $r$-th power map $x \mapsto (x_1^r, \dots, x_n^r)$ on $\mathbb{C}^n$. -/
def powVec (r : ℕ) {n : ℕ} (x : Fin n → ℂ) : Fin n → ℂ :=
  fun i ↦ x i ^ r

@[simp, grind =]
theorem powVec_apply (r : ℕ) {n : ℕ} (x : Fin n → ℂ) (i : Fin n) :
    powVec r x i = x i ^ r := rfl

/-- The power map `powVec r` is continuous on $\mathbb{C}^n$. -/
theorem continuous_powVec (n r : ℕ) : Continuous (powVec r (n := n)) :=
  continuous_pi fun i ↦ (continuous_apply i).pow r

/-- The power map `powVec r` is analytic on all of $\mathbb{C}^n$. -/
theorem analyticOnNhd_powVec (n r : ℕ) : AnalyticOnNhd ℂ (powVec r (n := n)) Set.univ := by
  refine DifferentiableOn.analyticOnNhd_of_finiteDimensional ?_ isOpen_univ
  intro x _
  exact (differentiableAt_pi.mpr fun i ↦ (differentiableAt_apply i x).pow r).differentiableWithinAt

theorem differentiable_powVec (n r : ℕ) : Differentiable ℂ (powVec r (n := n)) :=
  fun x ↦ (analyticOnNhd_powVec n r x (Set.mem_univ x)).differentiableAt

/-- `powVec r` maps $\Omega'$ into $Y'$. -/
theorem mapsTo_powVec_distinctPowDomain {n r : ℕ} :
    Set.MapsTo (powVec r (n := n)) (distinctPowDomain n r) (distinctSnDomain n) := by
  intro x hx
  refine ⟨fun i ↦ pow_ne_zero r (hx.1 i), fun i j hij ↦ hx.2 i j hij⟩

theorem powVec_surjective {n r : ℕ} (hr : 1 ≤ r) :
    Function.Surjective (powVec r (n := n)) := by
  intro y
  have hr0 : r ≠ 0 := by omega
  have hcoord : ∀ i : Fin n, ∃ z : ℂ, z ^ r = y i := fun i ↦ by
    by_cases hy : y i = 0
    · exact ⟨0, by simp [hy, hr0]⟩
    · refine ⟨Complex.exp (Complex.log (y i) / r), ?_⟩
      rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hr0),
        Complex.exp_log hy]
  choose x hx using hcoord
  exact ⟨x, funext hx⟩

theorem powVec_perm {r n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → ℂ) :
    powVec r (fun i ↦ x (σ⁻¹ i)) = fun i ↦ powVec r x (σ⁻¹ i) := rfl

end DomainsAndPowerMap

section PartialAndDeltaDeriv

/-- Coordinate partial derivative $\partial_{x_i} f(x)$ on functions
$\mathbb{C}^n \to \mathbb{C}$. -/
noncomputable def partialDeriv {n : ℕ} (i : Fin n) (f : (Fin n → ℂ) → ℂ)
    (x : Fin n → ℂ) : ℂ :=
  deriv (fun t ↦ f (Function.update x i t)) (x i)

theorem partialDeriv_def {n : ℕ} (i : Fin n) (f : (Fin n → ℂ) → ℂ) (x : Fin n → ℂ) :
    partialDeriv i f x = deriv (fun t ↦ f (Function.update x i t)) (x i) := rfl

/-- If `f` agrees with `g` on a neighborhood of `x`, then their $i$-th partial derivatives at `x`
coincide. -/
theorem partialDeriv_congr_nhds {n : ℕ} (i : Fin n) {f g : (Fin n → ℂ) → ℂ} {x : Fin n → ℂ}
    (h : f =ᶠ[nhds x] g) : partialDeriv i f x = partialDeriv i g x := by
  refine Filter.EventuallyEq.deriv_eq ?_
  have hcont : ContinuousAt (Function.update x i) (x i) :=
    continuousAt_pi.mpr fun j ↦ by
      classical
      by_cases hj : j = i
      · subst hj; simp only [Function.update_self]; exact continuousAt_id
      · simp [hj, continuousAt_const]
  have hup : Function.update x i (x i) = x := Function.update_eq_self i x
  exact hcont.tendsto.eventually (by rwa [hup])

/-- When `f` is complex-differentiable at `x`, `partialDeriv i f x` agrees with the directional
Fréchet derivative along `Pi.single i 1`. -/
theorem partialDeriv_eq_fderiv {n : ℕ} (i : Fin n) {f : (Fin n → ℂ) → ℂ} {x : Fin n → ℂ}
    (hf : DifferentiableAt ℂ f x) :
    partialDeriv i f x = fderiv ℂ f x (Pi.single i 1) := by
  classical
  have hline : HasDerivAt (fun t : ℂ ↦ Function.update x i t) (Pi.single i 1) (x i) := by
    rw [hasDerivAt_pi]
    intro j
    by_cases hj : j = i
    · subst hj
      simpa only [Function.update_self, Pi.single_eq_same] using hasDerivAt_id' (x j)
    · simp only [Function.update_of_ne hj, Pi.single_eq_of_ne hj]
      exact hasDerivAt_const (x i) (x j)
  have hf' : HasFDerivAt f (fderiv ℂ f (Function.update x i (x i)))
      (Function.update x i (x i)) := by
    rw [Function.update_eq_self]
    exact hf.hasFDerivAt
  have hcomp : HasDerivAt (fun t ↦ f (Function.update x i t))
      (fderiv ℂ f (Function.update x i (x i)) (Pi.single i 1)) (x i) :=
    hf'.comp_hasDerivAt (x i) hline
  simpa [partialDeriv] using hcomp.deriv

/-- The partial derivative of a multivariate polynomial evaluation coincides with evaluation of
`MvPolynomial.pderiv`. -/
theorem partialDeriv_eval {n : ℕ} (i : Fin n) (p : MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) :
    partialDeriv i (fun y ↦ MvPolynomial.eval y p) x =
      MvPolynomial.eval x (MvPolynomial.pderiv i p) := by
  classical
  have hp : DifferentiableAt ℂ (fun y ↦ MvPolynomial.eval y p) x :=
    (MvPolynomial.hasFDerivAt_eval p x).differentiableAt
  rw [partialDeriv_eq_fderiv i hp, (MvPolynomial.hasFDerivAt_eval p x).fderiv]
  simp [ContinuousLinearMap.proj_apply, Pi.single_apply]

theorem partialDeriv_const {n : ℕ} (i : Fin n) (c : ℂ) (x : Fin n → ℂ) :
    partialDeriv i (fun _ ↦ c) x = 0 := by
  simp [partialDeriv]

theorem partialDeriv_add {n : ℕ} (i : Fin n) {f g : (Fin n → ℂ) → ℂ} {x : Fin n → ℂ}
    (hf : DifferentiableAt ℂ (fun t ↦ f (Function.update x i t)) (x i))
    (hg : DifferentiableAt ℂ (fun t ↦ g (Function.update x i t)) (x i)) :
    partialDeriv i (f + g) x = partialDeriv i f x + partialDeriv i g x :=
  (hf.hasDerivAt.add hg.hasDerivAt).deriv

theorem partialDeriv_smul {n : ℕ} (i : Fin n) (c : ℂ) (f : (Fin n → ℂ) → ℂ) (x : Fin n → ℂ) :
    partialDeriv i (fun y ↦ c * f y) x = c * partialDeriv i f x := by
  simp [partialDeriv]

theorem partialDeriv_mul {n : ℕ} (i : Fin n) {f g : (Fin n → ℂ) → ℂ} {x : Fin n → ℂ}
    (hf : DifferentiableAt ℂ (fun t ↦ f (Function.update x i t)) (x i))
    (hg : DifferentiableAt ℂ (fun t ↦ g (Function.update x i t)) (x i)) :
    partialDeriv i (fun y ↦ f y * g y) x =
      partialDeriv i f x * g x + f x * partialDeriv i g x := by
  simpa [partialDeriv, Function.update_self] using deriv_fun_mul hf hg

/-- Transposition action on coordinate partial derivatives:
$\partial_{x_i}(\phi \circ s_{jk})(x) = (\partial_{s_{jk}(i)} \phi)(s_{jk} \cdot x)$. -/
theorem partialDeriv_comp_swap {n : ℕ} (i j k : Fin n) (f : (Fin n → ℂ) → ℂ) (x : Fin n → ℂ) :
    partialDeriv i (fun y ↦ f (fun m ↦ y (Equiv.swap j k m))) x =
      partialDeriv (Equiv.swap j k i) f (fun m ↦ x (Equiv.swap j k m)) := by
  classical
  have hfun : (fun t ↦ f (fun m ↦ Function.update x i t (Equiv.swap j k m))) =
      (fun t ↦ f (Function.update (fun m ↦ x (Equiv.swap j k m)) (Equiv.swap j k i) t)) := by
    ext t; congr 1; ext m
    by_cases hm : m = Equiv.swap j k i
    · subst hm; simp
    · have hm' : Equiv.swap j k m ≠ i := fun h ↦ hm (by rw [← h, Equiv.swap_apply_self])
      simp [hm, hm']
  simp only [partialDeriv, hfun, Equiv.swap_apply_self]

/-- The transferred order-$1$ differential operator
$\Delta_i := \frac{1}{r x_i^{r-1}} \partial_{x_i}$.
Defined on $\mathbb{C}^n \to \mathbb{C}$ with meaningful values on the regular domain $\Omega$. -/
noncomputable def deltaOp (r : ℕ) {n : ℕ} (i : Fin n) (φ : (Fin n → ℂ) → ℂ)
    (x : Fin n → ℂ) : ℂ :=
  ((r : ℂ) * x i ^ (r - 1))⁻¹ * partialDeriv i φ x

theorem deltaOp_def (r : ℕ) {n : ℕ} (i : Fin n) (φ : (Fin n → ℂ) → ℂ) (x : Fin n → ℂ) :
    deltaOp r i φ x = ((r : ℂ) * x i ^ (r - 1))⁻¹ * partialDeriv i φ x := rfl

theorem deltaOp_add {r n : ℕ} (i : Fin n) {f g : (Fin n → ℂ) → ℂ} {x : Fin n → ℂ}
    (hf : DifferentiableAt ℂ (fun t ↦ f (Function.update x i t)) (x i))
    (hg : DifferentiableAt ℂ (fun t ↦ g (Function.update x i t)) (x i)) :
    deltaOp r i (f + g) x = deltaOp r i f x + deltaOp r i g x := by
  simp [deltaOp, partialDeriv_add i hf hg, mul_add]

theorem deltaOp_smul {r n : ℕ} (i : Fin n) (c : ℂ) (f : (Fin n → ℂ) → ℂ) (x : Fin n → ℂ) :
    deltaOp r i (fun y ↦ c * f y) x = c * deltaOp r i f x := by
  simp [deltaOp, partialDeriv_smul, mul_left_comm]

theorem deltaOp_mul {r n : ℕ} (i : Fin n) {f g : (Fin n → ℂ) → ℂ} {x : Fin n → ℂ}
    (hf : DifferentiableAt ℂ (fun t ↦ f (Function.update x i t)) (x i))
    (hg : DifferentiableAt ℂ (fun t ↦ g (Function.update x i t)) (x i)) :
    deltaOp r i (fun y ↦ f y * g y) x = deltaOp r i f x * g x + f x * deltaOp r i g x := by
  simp only [deltaOp, partialDeriv_mul i hf hg]
  ring

theorem deltaOp_congr_nhds {r n : ℕ} (i : Fin n) {f g : (Fin n → ℂ) → ℂ} {x : Fin n → ℂ}
    (h : f =ᶠ[nhds x] g) : deltaOp r i f x = deltaOp r i g x := by
  simp [deltaOp, partialDeriv_congr_nhds i h]

/-- For $x^0 \in \Omega$, $r \ge 1$, and $\eta$ differentiable at $(x^0)^r$, setting
$\phi(x) = \eta(x^r)$ near $x^0$ yields $\Delta_i \phi(x^0) = (\partial_{y_i} \eta)((x^0)^r)$. -/
theorem transfer_lemma {r n : ℕ} (hr : 1 ≤ r) (i : Fin n) {η φ : (Fin n → ℂ) → ℂ}
    {x₀ : Fin n → ℂ} (hx₀ : x₀ ∈ regularDomain n)
    (hη : DifferentiableAt ℂ η (powVec r x₀))
    (hφ : φ =ᶠ[nhds x₀] fun x ↦ η (powVec r x)) :
    deltaOp r i φ x₀ = partialDeriv i η (powVec r x₀) := by
  classical
  rw [deltaOp_congr_nhds i hφ]
  have hline : (fun t ↦ η (powVec r (Function.update x₀ i t))) =
      fun t ↦ η (Function.update (powVec r x₀) i (t ^ r)) := by
    ext t; congr 1; ext j
    by_cases hj : j = i <;> simp [hj, powVec]
  have hdiff_line : DifferentiableAt ℂ (fun u ↦ η (Function.update (powVec r x₀) i u))
      (x₀ i ^ r) := by
    have hup : HasDerivAt (Function.update (powVec r x₀) i) (Pi.single i 1) (x₀ i ^ r) := by
      rw [hasDerivAt_pi]
      intro j
      by_cases hj : j = i
      · subst hj
        simpa only [Function.update_self, Pi.single_eq_same, powVec] using
          hasDerivAt_id' (x₀ j ^ r)
      · simp only [Function.update_of_ne hj, Pi.single_eq_of_ne hj]
        exact hasDerivAt_const (x₀ i ^ r) (powVec r x₀ j)
    have hη' : HasFDerivAt η (fderiv ℂ η (Function.update (powVec r x₀) i (x₀ i ^ r)))
        (Function.update (powVec r x₀) i (x₀ i ^ r)) := by
      have hupd : Function.update (powVec r x₀) i (x₀ i ^ r) = powVec r x₀ := by
        simp [powVec]
      rw [hupd]
      exact hη.hasFDerivAt
    exact (hη'.comp_hasDerivAt (x₀ i ^ r) hup).differentiableAt
  have hpow : HasDerivAt (fun t : ℂ ↦ t ^ r) ((r : ℂ) * x₀ i ^ (r - 1)) (x₀ i) := by
    simpa using hasDerivAt_pow r (x₀ i)
  have hcomp_deriv :
      deriv (fun t ↦ η (Function.update (powVec r x₀) i (t ^ r))) (x₀ i) =
        deriv (fun u ↦ η (Function.update (powVec r x₀) i u)) (x₀ i ^ r) *
          ((r : ℂ) * x₀ i ^ (r - 1)) :=
    (hdiff_line.hasDerivAt.comp (x₀ i) hpow).deriv
  have hnonzero : (r : ℂ) * x₀ i ^ (r - 1) ≠ 0 := by
    refine mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) ?_
    exact pow_ne_zero _ (hx₀ i)
  rw [deltaOp, partialDeriv, hline, hcomp_deriv, partialDeriv, powVec_apply,
    mul_comm _ ((r : ℂ) * x₀ i ^ (r - 1)), ← mul_assoc, inv_mul_cancel₀ hnonzero, one_mul]

/-- Direct verification for $\Delta_i^2$: computing $\Delta_i^2\phi = c^2 \partial_i^2 \phi +
c c' \partial_i \phi$ with $c(x_i) = \frac{1}{r} x_i^{1-r}$ directly cancels the $(r-1)/(r x_i^r)$
terms and matches $(\partial_{y_i}^2 \eta)((x^0)^r)$. -/
theorem deltaOp_sq_direct_verification {r n : ℕ} (hr : 1 ≤ r) (i : Fin n)
    {η : (Fin n → ℂ) → ℂ} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    (hη : DifferentiableOn ℂ η U) {x₀ : Fin n → ℂ} (hx₀ : x₀ ∈ regularDomain n)
    (hy₀ : powVec r x₀ ∈ U) :
    let c : ℂ → ℂ := fun t ↦ (r : ℂ)⁻¹ * (t ^ (r - 1))⁻¹
    let φ : (Fin n → ℂ) → ℂ := fun x ↦ η (powVec r x)
    let η₁ := partialDeriv i η (powVec r x₀)
    let η₂ := partialDeriv i (partialDeriv i η) (powVec r x₀)
    (c (x₀ i) ^ 2 * partialDeriv i (partialDeriv i φ) x₀ +
      c (x₀ i) * deriv c (x₀ i) * partialDeriv i φ x₀ = η₂) ∧
    (c (x₀ i) ^ 2 * partialDeriv i (partialDeriv i φ) x₀ =
      ((r : ℂ) - 1) / ((r : ℂ) * x₀ i ^ r) * η₁ + η₂) ∧
    (c (x₀ i) * deriv c (x₀ i) * partialDeriv i φ x₀ =
      -((r : ℂ) - 1) / ((r : ℂ) * x₀ i ^ r) * η₁) ∧
    (deltaOp r i (deltaOp r i φ) x₀ = η₂) := by
  classical
  intro c φ η₁ η₂
  have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hx₀i : x₀ i ≠ 0 := hx₀ i
  have hxp_ne : x₀ i ^ (r - 1) ≠ 0 := pow_ne_zero _ hx₀i
  have hpre : powVec r ⁻¹' U ∈ nhds x₀ :=
    (continuous_powVec n r).continuousAt.preimage_mem_nhds (hU.mem_nhds hy₀)
  have hreg_nhds : regularDomain n ∈ nhds x₀ := (isOpen_regularDomain n).mem_nhds hx₀
  have hη_nhds : ∀ᶠ x in nhds x₀, DifferentiableAt ℂ η (powVec r x) :=
    Filter.eventually_of_mem hpre fun x hx ↦ hη.differentiableAt (hU.mem_nhds hx)
  have hη'_diff : DifferentiableOn ℂ (partialDeriv i η) U := by
    intro y hy
    have hfd := ((hη.analyticOnNhd_of_finiteDimensional hU).fderiv y hy).differentiableAt
    have heq : partialDeriv i η =ᶠ[nhds y] fun z ↦ fderiv ℂ η z (Pi.single i 1) :=
      Filter.eventually_of_mem (hU.mem_nhds hy) fun z hz ↦
        partialDeriv_eq_fderiv i (hη.differentiableAt (hU.mem_nhds hz))
    have hclm := hfd.clm_apply (differentiableAt_const (Pi.single i (1 : ℂ)))
    exact (hclm.congr_of_eventuallyEq heq).differentiableWithinAt
  have h_delta_eq : deltaOp r i (deltaOp r i φ) x₀ = η₂ := by
    have hev : deltaOp r i φ =ᶠ[nhds x₀] fun x ↦ partialDeriv i η (powVec r x) := by
      refine Filter.eventually_of_mem (Filter.inter_mem hreg_nhds hpre) fun x ⟨hxreg, hxpre⟩ ↦ ?_
      exact transfer_lemma hr i hxreg (hη.differentiableAt (hU.mem_nhds hxpre))
        Filter.EventuallyEq.rfl
    rw [deltaOp_congr_nhds i hev]
    exact transfer_lemma hr i hx₀ (hη'_diff.differentiableAt (hU.mem_nhds hy₀))
      Filter.EventuallyEq.rfl
  have hc_deriv : deriv c (x₀ i) = -((r : ℂ) - 1) * (r : ℂ)⁻¹ * (x₀ i ^ r)⁻¹ := by
    have hd_inv : HasDerivAt (fun t : ℂ ↦ (t ^ (r - 1))⁻¹)
        (-(((r - 1 : ℕ) : ℂ) * x₀ i ^ (r - 1 - 1)) / (x₀ i ^ (r - 1)) ^ 2) (x₀ i) :=
      (hasDerivAt_pow (r - 1) (x₀ i)).inv hxp_ne
    have hpow_simp : -(((r - 1 : ℕ) : ℂ) * x₀ i ^ (r - 1 - 1)) / (x₀ i ^ (r - 1)) ^ 2 =
        -((r : ℂ) - 1) * (x₀ i ^ r)⁻¹ := by
      rcases r with _ | r'
      · omega
      · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
        rcases r' with _ | r''
        · simp
        · simp only [Nat.add_sub_cancel, pow_succ]
          field_simp [hx₀i]
    rw [hpow_simp] at hd_inv
    have hc_hd := hd_inv.const_mul (r : ℂ)⁻¹
    rw [hc_hd.deriv]
    ring
  have hline_up : ContinuousAt (Function.update x₀ i) (x₀ i) :=
    continuousAt_pi.mpr fun j ↦ by
      by_cases hj : j = i
      · subst hj; simp only [Function.update_self]; exact continuousAt_id
      · simp [hj, continuousAt_const]
  have hup_self : Function.update x₀ i (x₀ i) = x₀ := Function.update_eq_self i x₀
  have hf1_eq : (fun t ↦ partialDeriv i φ (Function.update x₀ i t)) =ᶠ[nhds (x₀ i)]
      fun t ↦ (r : ℂ) * t ^ (r - 1) * partialDeriv i η (powVec r (Function.update x₀ i t)) := by
    have hline_ev : ∀ᶠ t in nhds (x₀ i),
        Function.update x₀ i t ∈ regularDomain n ∩ powVec r ⁻¹' U := by
      refine hline_up.tendsto.eventually ?_
      rw [hup_self]
      exact Filter.inter_mem hreg_nhds hpre
    refine hline_ev.mono fun t ⟨ht_reg, ht_pre⟩ ↦ ?_
    have ht_diff : DifferentiableAt ℂ η (powVec r (Function.update x₀ i t)) :=
      hη.differentiableAt (hU.mem_nhds ht_pre)
    have ht_tr := transfer_lemma hr i ht_reg ht_diff (φ := φ) Filter.EventuallyEq.rfl
    have ht_ne : (r : ℂ) * t ^ (r - 1) ≠ 0 := by
      refine mul_ne_zero hr0 (pow_ne_zero _ ?_)
      simpa using ht_reg i
    rw [deltaOp, Function.update_self] at ht_tr
    calc partialDeriv i φ (Function.update x₀ i t)
        = ((r : ℂ) * t ^ (r - 1)) * (((r : ℂ) * t ^ (r - 1))⁻¹ *
            partialDeriv i φ (Function.update x₀ i t)) := by
          rw [← mul_assoc, mul_inv_cancel₀ ht_ne, one_mul]
      _ = (r : ℂ) * t ^ (r - 1) * partialDeriv i η (powVec r (Function.update x₀ i t)) := by
          rw [ht_tr]
  have hd_phi_1 : partialDeriv i φ x₀ = (r : ℂ) * x₀ i ^ (r - 1) * η₁ := by
    have h0 := hf1_eq.eq_of_nhds
    simpa [partialDeriv, Function.update_self, η₁] using h0
  have hd_eta_comp :
      HasDerivAt (fun t ↦ partialDeriv i η (powVec r (Function.update x₀ i t)))
        (((r : ℂ) * x₀ i ^ (r - 1)) * η₂) (x₀ i) := by
    have hline_fun : (fun t ↦ partialDeriv i η (powVec r (Function.update x₀ i t))) =
        fun t ↦ partialDeriv i η (Function.update (powVec r x₀) i (t ^ r)) := by
      ext t; congr 1; ext j
      by_cases hj : j = i <;> simp [hj, powVec]
    rw [hline_fun]
    have hη'd : DifferentiableAt ℂ (partialDeriv i η) (powVec r x₀) :=
      hη'_diff.differentiableAt (hU.mem_nhds hy₀)
    have hline_der : HasDerivAt (Function.update (powVec r x₀) i) (Pi.single i 1) (x₀ i ^ r) := by
      rw [hasDerivAt_pi]; intro j
      by_cases hj : j = i
      · subst hj
        simpa only [Function.update_self, Pi.single_eq_same, powVec] using
          hasDerivAt_id' (x₀ j ^ r)
      · simp only [Function.update_of_ne hj, Pi.single_eq_of_ne hj]
        exact hasDerivAt_const (x₀ i ^ r) (powVec r x₀ j)
    have hη'_fderiv : HasFDerivAt (partialDeriv i η)
        (fderiv ℂ (partialDeriv i η) (Function.update (powVec r x₀) i (x₀ i ^ r)))
        (Function.update (powVec r x₀) i (x₀ i ^ r)) := by
      have hupd : Function.update (powVec r x₀) i (x₀ i ^ r) = powVec r x₀ := by
        simp [powVec]
      rw [hupd]
      exact hη'd.hasFDerivAt
    have hη'_line : HasDerivAt (fun u ↦ partialDeriv i η (Function.update (powVec r x₀) i u))
        η₂ (x₀ i ^ r) := by
      have hcomp := hη'_fderiv.comp_hasDerivAt (x₀ i ^ r) hline_der
      have heq : fderiv ℂ (partialDeriv i η) (Function.update (powVec r x₀) i (x₀ i ^ r))
          (Pi.single i 1) = η₂ := by
        have hupd : Function.update (powVec r x₀) i (x₀ i ^ r) = powVec r x₀ := by
          simp [powVec]
        rw [hupd]
        exact (partialDeriv_eq_fderiv i hη'd).symm
      rwa [heq] at hcomp
    have hpow := hasDerivAt_pow r (x₀ i)
    have htot := hη'_line.comp (x₀ i) hpow
    rwa [mul_comm] at htot
  have hd_prod :
      deriv
        (fun t ↦ (r : ℂ) * t ^ (r - 1) * partialDeriv i η (powVec r (Function.update x₀ i t)))
        (x₀ i) =
        (r : ℂ) * (((r - 1 : ℕ) : ℂ) * x₀ i ^ (r - 1 - 1)) * η₁ +
          ((r : ℂ) * x₀ i ^ (r - 1)) * (((r : ℂ) * x₀ i ^ (r - 1)) * η₂) := by
    have hpow1 : HasDerivAt (fun t : ℂ ↦ (r : ℂ) * t ^ (r - 1))
        ((r : ℂ) * (((r - 1 : ℕ) : ℂ) * x₀ i ^ (r - 1 - 1))) (x₀ i) :=
      (hasDerivAt_pow (r - 1) (x₀ i)).const_mul (r : ℂ)
    rw [deriv_fun_mul hpow1.differentiableAt hd_eta_comp.differentiableAt,
      hpow1.deriv, hd_eta_comp.deriv]
    simp [η₁]
  have hd_phi_2 : partialDeriv i (partialDeriv i φ) x₀ =
      (r : ℂ) * ((r : ℂ) - 1) * x₀ i ^ (r - 2) * η₁ +
        (r : ℂ) ^ 2 * x₀ i ^ (2 * r - 2) * η₂ := by
    have hder : partialDeriv i (partialDeriv i φ) x₀ =
        (r : ℂ) * (((r - 1 : ℕ) : ℂ) * x₀ i ^ (r - 1 - 1)) * η₁ +
          ((r : ℂ) * x₀ i ^ (r - 1)) * (((r : ℂ) * x₀ i ^ (r - 1)) * η₂) := by
      rw [partialDeriv, hf1_eq.deriv_eq, hd_prod]
    rw [hder]
    rcases r with _ | r'
    · omega
    · rcases r' with _ | r''
      · simp
      · have hs1 : r'' + 1 + 1 - 1 = r'' + 1 := by omega
        have hs2 : r'' + 1 + 1 - 2 = r'' := by omega
        have hs3 : r'' + 1 - 1 = r'' := by omega
        have hs4 : 2 * (r'' + 1 + 1) - 2 = (r'' + 1) + (r'' + 1) := by omega
        rw [hs1, hs2, hs3, hs4, pow_add]
        push_cast
        ring
  have hterm1 : c (x₀ i) ^ 2 * partialDeriv i (partialDeriv i φ) x₀ =
      ((r : ℂ) - 1) / ((r : ℂ) * x₀ i ^ r) * η₁ + η₂ := by
    rw [hd_phi_2]
    dsimp [c]
    rcases r with _ | r'
    · omega
    · rcases r' with _ | r''
      · simp
      · have hs1 : r'' + 1 + 1 - 1 = r'' + 1 := by omega
        have hs2 : r'' + 1 + 1 - 2 = r'' := by omega
        have hs4 : 2 * (r'' + 1 + 1) - 2 = 2 * (r'' + 1) := by omega
        have hxpr'' : x₀ i ^ r'' ≠ 0 := pow_ne_zero _ hx₀i
        have hpow_r : x₀ i ^ (r'' + 1 + 1) = x₀ i ^ 2 * x₀ i ^ r'' := by
          rw [← pow_add]; congr 1; omega
        have hpow_p1 : x₀ i ^ (r'' + 1) = x₀ i * x₀ i ^ r'' := pow_succ' _ _
        have hr0' : (2 + (r'' : ℂ)) ≠ 0 := by exact_mod_cast (by omega : 2 + r'' ≠ 0)
        rw [hs1, hs2, hs4, pow_mul, hpow_r, hpow_p1]
        push_cast
        field_simp [hr0', hx₀i, hxpr'']
        have hc : (2 + (r'' : ℂ)) * (2 + (r'' : ℂ))⁻¹ = 1 := mul_inv_cancel₀ hr0'
        linear_combination (x₀ i ^ 2 * x₀ i ^ (r'' * 2) * η₂) * hc
  have hterm2 : c (x₀ i) * deriv c (x₀ i) * partialDeriv i φ x₀ =
      -((r : ℂ) - 1) / ((r : ℂ) * x₀ i ^ r) * η₁ := by
    rw [hc_deriv, hd_phi_1]
    dsimp [c]
    have hpow_eq : x₀ i ^ r = x₀ i * x₀ i ^ (r - 1) := by
      cases r with
      | zero => omega
      | succ k => simp [pow_succ']
    rw [hpow_eq]
    field_simp [hr0, hxp_ne, hx₀i]
  refine ⟨?_, hterm1, hterm2, h_delta_eq⟩
  rw [hterm1, hterm2]
  ring

end PartialAndDeltaDeriv

section TransferPrinciple

/-- A rational multiplier $q(y) = \mathrm{num}(y) / \mathrm{den}(y)$ in $\mathbb{C}(y_1,\dots,y_n)$,
with `den ≠ 0`. -/
@[ext]
structure RatMultiplier (n : ℕ) where
  /-- Numerator polynomial. -/
  num : MvPolynomial (Fin n) ℂ
  /-- Denominator polynomial. -/
  den : MvPolynomial (Fin n) ℂ
  /-- Nonzeroness of the denominator polynomial. -/
  den_ne_zero : den ≠ 0

/-- Evaluation of a `RatMultiplier` at a point $y \in \mathbb{C}^n$. -/
noncomputable def RatMultiplier.eval {n : ℕ} (q : RatMultiplier n) (y : Fin n → ℂ) : ℂ :=
  MvPolynomial.eval y q.num / MvPolynomial.eval y q.den

theorem RatMultiplier.eval_def {n : ℕ} (q : RatMultiplier n) (y : Fin n → ℂ) :
    q.eval y = MvPolynomial.eval y q.num / MvPolynomial.eval y q.den := rfl

theorem RatMultiplier.differentiableOn {n : ℕ} (q : RatMultiplier n)
    {U : Set (Fin n → ℂ)} (hU : ∀ y ∈ U, MvPolynomial.eval y q.den ≠ 0) :
    DifferentiableOn ℂ q.eval U := by
  intro y hy
  have hnum : DifferentiableAt ℂ (fun z ↦ MvPolynomial.eval z q.num) y :=
    (MvPolynomial.hasFDerivAt_eval q.num y).differentiableAt
  have hden : DifferentiableAt ℂ (fun z ↦ MvPolynomial.eval z q.den) y :=
    (MvPolynomial.hasFDerivAt_eval q.den y).differentiableAt
  have heq : q.eval = fun z ↦ MvPolynomial.eval z q.num * (MvPolynomial.eval z q.den)⁻¹ := by
    ext z; simp [RatMultiplier.eval, div_eq_mul_inv]
  rw [heq]
  exact (hnum.mul (hden.inv (hU y hy))).differentiableWithinAt

/-- Inductive class $\mathcal{L}$ of differential-difference operators acting on functions of
$y = (y_1, \dots, y_n)$: generated by $\partial_{y_i}$, multiplication by rational functions
$q(y) \in \mathbb{C}(y_1,\dots,y_n)$, coordinate transpositions $s_{ij}$, sums, and compositions. -/
inductive TransferOp (n : ℕ) : Type
  | pderiv (i : Fin n)
  | ratMul (q : RatMultiplier n)
  | swap (i j : Fin n)
  | add (L₁ L₂ : TransferOp n)
  | comp (L₁ L₂ : TransferOp n)

namespace TransferOp

/-- Action of $L \in \mathcal{L}$ on functions $\eta : \mathbb{C}^n \to \mathbb{C}$ in the
$y$-variables. -/
noncomputable def evalY {n : ℕ} : TransferOp n → ((Fin n → ℂ) → ℂ) → ((Fin n → ℂ) → ℂ)
  | pderiv i, η => partialDeriv i η
  | ratMul q, η => fun y ↦ q.eval y * η y
  | swap i j, η => fun y ↦ η (fun k ↦ y (Equiv.swap i j k))
  | add L₁ L₂, η => evalY L₁ η + evalY L₂ η
  | comp L₁ L₂, η => evalY L₁ (evalY L₂ η)

/-- Action of the transferred operator $\widetilde{L}$ on functions $\phi : \mathbb{C}^n \to
\mathbb{C}$ in the $x$-variables, substituting $\partial_{y_i} \mapsto \Delta_i$,
$q(y) \mapsto q(x^r)$, and $s_{ij} \mapsto \sigma_{ij}$. -/
noncomputable def evalX (r : ℕ) {n : ℕ} :
    TransferOp n → ((Fin n → ℂ) → ℂ) → ((Fin n → ℂ) → ℂ)
  | pderiv i, φ => deltaOp r i φ
  | ratMul q, φ => fun x ↦ q.eval (powVec r x) * φ x
  | swap i j, φ => fun x ↦ φ (fun k ↦ x (Equiv.swap i j k))
  | add L₁ L₂, φ => evalX r L₁ φ + evalX r L₂ φ
  | comp L₁ L₂, φ => evalX r L₁ (evalX r L₂ φ)

@[simp] theorem evalY_pderiv {n : ℕ} (i : Fin n) (η : (Fin n → ℂ) → ℂ) :
    evalY (pderiv i) η = partialDeriv i η := rfl

@[simp] theorem evalY_ratMul {n : ℕ} (q : RatMultiplier n) (η : (Fin n → ℂ) → ℂ) (y : Fin n → ℂ) :
    evalY (ratMul q) η y = q.eval y * η y := rfl

@[simp] theorem evalY_swap {n : ℕ} (i j : Fin n) (η : (Fin n → ℂ) → ℂ) (y : Fin n → ℂ) :
    evalY (swap i j) η y = η (fun k ↦ y (Equiv.swap i j k)) := rfl

@[simp] theorem evalY_add {n : ℕ} (L₁ L₂ : TransferOp n) (η : (Fin n → ℂ) → ℂ) :
    evalY (add L₁ L₂) η = evalY L₁ η + evalY L₂ η := rfl

@[simp] theorem evalY_comp {n : ℕ} (L₁ L₂ : TransferOp n) (η : (Fin n → ℂ) → ℂ) :
    evalY (comp L₁ L₂) η = evalY L₁ (evalY L₂ η) := rfl

@[simp] theorem evalX_pderiv (r : ℕ) {n : ℕ} (i : Fin n) (φ : (Fin n → ℂ) → ℂ) :
    evalX r (pderiv i) φ = deltaOp r i φ := rfl

@[simp] theorem evalX_ratMul (r : ℕ) {n : ℕ} (q : RatMultiplier n) (φ : (Fin n → ℂ) → ℂ)
    (x : Fin n → ℂ) :
    evalX r (ratMul q) φ x = q.eval (powVec r x) * φ x := rfl

@[simp] theorem evalX_swap (r : ℕ) {n : ℕ} (i j : Fin n) (φ : (Fin n → ℂ) → ℂ) (x : Fin n → ℂ) :
    evalX r (swap i j) φ x = φ (fun k ↦ x (Equiv.swap i j k)) := rfl

@[simp] theorem evalX_add (r : ℕ) {n : ℕ} (L₁ L₂ : TransferOp n) (φ : (Fin n → ℂ) → ℂ) :
    evalX r (add L₁ L₂) φ = evalX r L₁ φ + evalX r L₂ φ := rfl

@[simp] theorem evalX_comp (r : ℕ) {n : ℕ} (L₁ L₂ : TransferOp n) (φ : (Fin n → ℂ) → ℂ) :
    evalX r (comp L₁ L₂) φ = evalX r L₁ (evalX r L₂ φ) := rfl

/-- The set of coordinate transpositions occurring in an operator $L \in \mathcal{L}$. -/
def usedSwaps {n : ℕ} : TransferOp n → Set (Equiv.Perm (Fin n))
  | pderiv _ => ∅
  | ratMul _ => ∅
  | swap i j => {Equiv.swap i j}
  | add L₁ L₂ => usedSwaps L₁ ∪ usedSwaps L₂
  | comp L₁ L₂ => usedSwaps L₁ ∪ usedSwaps L₂

/-- The subgroup of $S_n$ generated by all transpositions occurring in $L \in \mathcal{L}$. -/
def swapSubgroup {n : ℕ} (L : TransferOp n) : Subgroup (Equiv.Perm (Fin n)) :=
  Subgroup.closure L.usedSwaps

theorem swapSubgroup_add_left {n : ℕ} (L₁ L₂ : TransferOp n) :
    L₁.swapSubgroup ≤ (add L₁ L₂).swapSubgroup :=
  Subgroup.closure_mono Set.subset_union_left

theorem swapSubgroup_add_right {n : ℕ} (L₁ L₂ : TransferOp n) :
    L₂.swapSubgroup ≤ (add L₁ L₂).swapSubgroup :=
  Subgroup.closure_mono Set.subset_union_right

theorem swapSubgroup_comp_left {n : ℕ} (L₁ L₂ : TransferOp n) :
    L₁.swapSubgroup ≤ (comp L₁ L₂).swapSubgroup :=
  Subgroup.closure_mono Set.subset_union_left

theorem swapSubgroup_comp_right {n : ℕ} (L₁ L₂ : TransferOp n) :
    L₂.swapSubgroup ≤ (comp L₁ L₂).swapSubgroup :=
  Subgroup.closure_mono Set.subset_union_right

/-- All rational-multiplier denominator polynomials appearing in $L \in \mathcal{L}$. -/
noncomputable def denoms {n : ℕ} : TransferOp n → Finset (MvPolynomial (Fin n) ℂ)
  | pderiv _ => ∅
  | ratMul q => {q.den}
  | swap _ _ => ∅
  | add L₁ L₂ => by classical exact denoms L₁ ∪ denoms L₂
  | comp L₁ L₂ => by classical exact denoms L₁ ∪ denoms L₂

private theorem differentiableOn_evalY_of_invariant {n : ℕ} (L : TransferOp n)
    {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    (hstab : ∀ σ ∈ L.swapSubgroup, ∀ y ∈ U, (fun k ↦ y (σ⁻¹ k)) ∈ U)
    (hden : ∀ q ∈ L.denoms, ∀ y ∈ U, MvPolynomial.eval y q ≠ 0)
    {η : (Fin n → ℂ) → ℂ} (hη : DifferentiableOn ℂ η U) :
    DifferentiableOn ℂ (evalY L η) U := by
  classical
  induction L generalizing U η with
  | pderiv i =>
    intro y hy
    have hfd := ((hη.analyticOnNhd_of_finiteDimensional hU).fderiv y hy).differentiableAt
    have hev : partialDeriv i η =ᶠ[nhds y] fun z ↦ fderiv ℂ η z (Pi.single i 1) :=
      Filter.eventually_of_mem (hU.mem_nhds hy) fun z hz ↦
        partialDeriv_eq_fderiv i (hη.differentiableAt (hU.mem_nhds hz))
    have hclm := hfd.clm_apply (differentiableAt_const (Pi.single i (1 : ℂ)))
    exact (hclm.congr_of_eventuallyEq hev).differentiableWithinAt
  | ratMul q =>
    have hq : DifferentiableOn ℂ q.eval U :=
      q.differentiableOn fun y hy ↦ hden q.den (by simp [denoms]) y hy
    exact hq.mul hη
  | swap i j =>
    have hmem : Equiv.swap i j ∈ (swap i j).swapSubgroup :=
      Subgroup.subset_closure (Set.mem_singleton _)
    let hlin : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) :=
      { toFun := fun y k ↦ y (Equiv.swap i j k)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        cont := continuous_pi fun k ↦ continuous_apply (Equiv.swap i j k) }
    intro y hy
    have hinv : (Equiv.swap i j)⁻¹ = Equiv.swap i j := Equiv.symm_swap i j
    have hy' : hlin y ∈ U := by
      change (fun k ↦ y (Equiv.swap i j k)) ∈ U
      simpa [hinv] using hstab _ hmem y hy
    exact ((hη.differentiableAt (hU.mem_nhds hy')).comp y
      hlin.differentiableAt).differentiableWithinAt
  | add L₁ L₂ ih₁ ih₂ =>
    refine DifferentiableOn.add ?_ ?_
    · exact ih₁ hU (fun σ hσ ↦ hstab σ (swapSubgroup_add_left L₁ L₂ hσ))
        (fun q hq ↦ hden q (by simp [denoms, hq])) hη
    · exact ih₂ hU (fun σ hσ ↦ hstab σ (swapSubgroup_add_right L₁ L₂ hσ))
        (fun q hq ↦ hden q (by simp [denoms, hq])) hη
  | comp L₁ L₂ ih₁ ih₂ =>
    refine ih₁ hU (fun σ hσ ↦ hstab σ (swapSubgroup_comp_left L₁ L₂ hσ))
      (fun q hq ↦ hden q (by simp [denoms, hq])) ?_
    exact ih₂ hU (fun σ hσ ↦ hstab σ (swapSubgroup_comp_right L₁ L₂ hσ))
      (fun q hq ↦ hden q (by simp [denoms, hq])) hη

private theorem transfer_principle_invariant {r n : ℕ} (hr : 1 ≤ r) (L : TransferOp n)
    {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    (hstab : ∀ σ ∈ L.swapSubgroup, ∀ y ∈ U, (fun k ↦ y (σ⁻¹ k)) ∈ U)
    (hden : ∀ q ∈ L.denoms, ∀ y ∈ U, MvPolynomial.eval y q ≠ 0)
    {η φ : (Fin n → ℂ) → ℂ} (hη : DifferentiableOn ℂ η U)
    (hφ : ∀ x ∈ regularDomain n, powVec r x ∈ U → φ x = η (powVec r x)) :
    ∀ x ∈ regularDomain n, powVec r x ∈ U → evalX r L φ x = evalY L η (powVec r x) := by
  classical
  induction L generalizing η φ with
  | pderiv i =>
    intro x hx hy
    have heq : φ =ᶠ[nhds x] fun z ↦ η (powVec r z) := by
      have hpre : powVec r ⁻¹' U ∈ nhds x :=
        (continuous_powVec n r).continuousAt.preimage_mem_nhds (hU.mem_nhds hy)
      exact Filter.eventually_of_mem
        (Filter.inter_mem ((isOpen_regularDomain n).mem_nhds hx) hpre)
        fun z hz ↦ hφ z hz.1 hz.2
    exact transfer_lemma hr i hx (hη.differentiableAt (hU.mem_nhds hy)) heq
  | ratMul q =>
    intro x hx hy
    simp only [evalX_ratMul, evalY_ratMul, hφ x hx hy]
  | swap i j =>
    intro x hx hy
    simp only [evalX_swap, evalY_swap]
    have hx' : (fun k ↦ x (Equiv.swap i j k)) ∈ regularDomain n := fun k ↦ hx _
    have hy' : powVec r (fun k ↦ x (Equiv.swap i j k)) ∈ U := by
      have hinv : (Equiv.swap i j)⁻¹ = Equiv.swap i j := Equiv.symm_swap i j
      have hmem : Equiv.swap i j ∈ (swap i j).swapSubgroup :=
        Subgroup.subset_closure (Set.mem_singleton _)
      have hpt : (fun k ↦ powVec r x ((Equiv.swap i j)⁻¹ k)) =
          powVec r (fun k ↦ x (Equiv.swap i j k)) := by
        ext k; simp [powVec, hinv]
      rw [← hpt]
      exact hstab _ hmem (powVec r x) hy
    rw [hφ _ hx' hy']
    rfl
  | add L₁ L₂ ih₁ ih₂ =>
    intro x hx hy
    simp only [evalX_add, evalY_add, Pi.add_apply]
    rw [ih₁ (fun σ hσ ↦ hstab σ (swapSubgroup_add_left L₁ L₂ hσ))
        (fun q hq ↦ hden q (by simp [denoms, hq])) hη hφ x hx hy,
      ih₂ (fun σ hσ ↦ hstab σ (swapSubgroup_add_right L₁ L₂ hσ))
        (fun q hq ↦ hden q (by simp [denoms, hq])) hη hφ x hx hy]
  | comp L₁ L₂ ih₁ ih₂ =>
    intro x hx hy
    simp only [evalX_comp, evalY_comp]
    have hη₂ : DifferentiableOn ℂ (evalY L₂ η) U :=
      differentiableOn_evalY_of_invariant L₂ hU
        (fun σ hσ ↦ hstab σ (swapSubgroup_comp_right L₁ L₂ hσ))
        (fun q hq ↦ hden q (by simp [denoms, hq])) hη
    have hφ₂ : ∀ z ∈ regularDomain n, powVec r z ∈ U → evalX r L₂ φ z = evalY L₂ η (powVec r z) :=
      fun z hz hzy ↦ ih₂ (fun σ hσ ↦ hstab σ (swapSubgroup_comp_right L₁ L₂ hσ))
        (fun q hq ↦ hden q (by simp [denoms, hq])) hη hφ z hz hzy
    exact ih₁ (fun σ hσ ↦ hstab σ (swapSubgroup_comp_left L₁ L₂ hσ))
      (fun q hq ↦ hden q (by simp [denoms, hq])) hη₂ hφ₂ x hx hy

/-- For $L \in \mathcal{L}$, $x^0 \in \Omega$, $r \ge 1$, and $\eta$ holomorphic on an open set
$U$ containing $\sigma(y^0)$ for every $\sigma$ in the subgroup generated by transpositions in $L$
(with all rational denominators of $L$ nonvanishing on those orbit points), setting
$\phi(x) := \eta(x^r)$ yields $\widetilde{L}\phi(x^0) = (L\eta)((x^0)^r)$. -/
theorem transfer_principle {r n : ℕ} (hr : 1 ≤ r) (L : TransferOp n) {U : Set (Fin n → ℂ)}
    (hU : IsOpen U) {η : (Fin n → ℂ) → ℂ} (hη : DifferentiableOn ℂ η U) {x₀ : Fin n → ℂ}
    (hx₀ : x₀ ∈ regularDomain n)
    (horbit : ∀ σ ∈ L.swapSubgroup, (fun k ↦ powVec r x₀ (σ⁻¹ k)) ∈ U)
    (hden : ∀ q ∈ L.denoms, ∀ σ ∈ L.swapSubgroup,
      MvPolynomial.eval (fun k ↦ powVec r x₀ (σ⁻¹ k)) q ≠ 0) :
    evalX r L (fun x ↦ η (powVec r x)) x₀ = evalY L η (powVec r x₀) := by
  classical
  let K := L.swapSubgroup
  let permAct : Equiv.Perm (Fin n) → (Fin n → ℂ) → (Fin n → ℂ) :=
    fun σ y k ↦ y (σ⁻¹ k)
  let U₀ : Set (Fin n → ℂ) :=
    {y | ∀ σ ∈ K, permAct σ y ∈ U ∧ ∀ q ∈ L.denoms, MvPolynomial.eval (permAct σ y) q ≠ 0}
  have hcont_perm : ∀ σ : Equiv.Perm (Fin n), Continuous (permAct σ) := fun σ ↦
    continuous_pi fun k ↦ continuous_apply (σ⁻¹ k)
  have hU₀_open : IsOpen U₀ := by
    have heq : U₀ = ⋂ σ : K, permAct σ.1 ⁻¹'
        (U ∩ ⋂ q ∈ L.denoms, {y | MvPolynomial.eval y q ≠ 0}) := by
      ext y; simp [U₀, K]
    rw [heq]
    refine isOpen_iInter_of_finite fun σ ↦ (hU.inter ?_).preimage (hcont_perm σ.1)
    refine isOpen_biInter_finset fun q _ ↦ ?_
    exact (isClosed_eq (MvPolynomial.continuous_eval (p := q)) continuous_const).isOpen_compl
  have hact1 : ∀ y : Fin n → ℂ, permAct (1 : Equiv.Perm (Fin n)) y = y := fun y ↦ by
    ext k
    change y (((1 : Equiv.Perm (Fin n))⁻¹) k) = y k
    rw [inv_one]
    rfl
  have hU₀_sub : U₀ ⊆ U := fun y hy ↦ by
    simpa [hact1 y] using (hy 1 K.one_mem).1
  have hU₀_stab : ∀ σ ∈ L.swapSubgroup, ∀ y ∈ U₀, permAct σ y ∈ U₀ := by
    intro σ hσ y hy τ hτ
    have hmul : permAct τ (permAct σ y) = permAct (τ * σ) y := by
      ext k
      change y (σ⁻¹ (τ⁻¹ k)) = y ((τ * σ)⁻¹ k)
      rw [mul_inv_rev, Equiv.Perm.coe_mul, Function.comp_apply]
    rw [hmul]
    exact hy (τ * σ) (K.mul_mem hτ hσ)
  have hU₀_den : ∀ q ∈ L.denoms, ∀ y ∈ U₀, MvPolynomial.eval y q ≠ 0 := fun q hq y hy ↦ by
    simpa [hact1 y] using (hy 1 K.one_mem).2 q hq
  have hy₀ : powVec r x₀ ∈ U₀ := fun σ hσ ↦ ⟨horbit σ hσ, fun q hq ↦ hden q hq σ hσ⟩
  exact transfer_principle_invariant hr L hU₀_open hU₀_stab hU₀_den (hη.mono hU₀_sub)
    (fun _ _ _ ↦ rfl) x₀ hx₀ hy₀

/-- For $n = 3$ and $L = s_{01} \circ s_{12}$, holomorphy at $y^0$, $s_{01}(y^0)$, and
$s_{12}(y^0)$ individually does not suffice for holomorphy at the composite orbit point
$s_{12}(s_{01}(y^0))$ needed in the composition step, motivating the subgroup-closure hypothesis
of `transfer_principle`. -/
theorem exists_transferOp_comp_swap_requires_subgroup_closure :
    ∃ (L : TransferOp 3) (y₀ : Fin 3 → ℂ) (U : Set (Fin 3 → ℂ)),
      IsOpen U ∧ y₀ ∈ U ∧
      (fun k ↦ y₀ (Equiv.swap 0 1 k)) ∈ U ∧
      (fun k ↦ y₀ (Equiv.swap 1 2 k)) ∈ U ∧
      ∃ σ ∈ L.swapSubgroup, (fun k ↦ y₀ (σ⁻¹ k)) ∉ U := by
  let L : TransferOp 3 := TransferOp.comp (TransferOp.swap 0 1) (TransferOp.swap 1 2)
  let y₀ : Fin 3 → ℂ := ![1, 2, 3]
  let z_comp : Fin 3 → ℂ := ![2, 3, 1]
  let U : Set (Fin 3 → ℂ) := {z_comp}ᶜ
  refine ⟨L, y₀, U, isOpen_compl_singleton, ?_, ?_, ?_,
    Equiv.swap 1 2 * Equiv.swap 0 1, ?_, ?_⟩
  · intro h
    have h0 := congrFun h 0
    simp [y₀, z_comp] at h0
  · intro h
    have h1 := congrFun h 1
    have hsw : Equiv.swap (0 : Fin 3) 1 1 = 0 := by decide
    rw [hsw] at h1
    norm_num [y₀, z_comp] at h1
  · intro h
    have h0 := congrFun h 0
    have hsw : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
    rw [hsw] at h0
    norm_num [y₀, z_comp] at h0
  · refine L.swapSubgroup.mul_mem ?_ ?_
    · exact Subgroup.subset_closure (Or.inr rfl)
    · exact Subgroup.subset_closure (Or.inl rfl)
  · intro hmem
    apply hmem
    ext k
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 1 2 * Equiv.swap 0 1
    have hact : ∀ j : Fin 3, σ⁻¹ j = Equiv.swap 0 1 (Equiv.swap 1 2 j) := by
      intro j
      dsimp [σ]
      rw [← Equiv.Perm.inv_def, mul_inv_rev, Equiv.Perm.inv_def, Equiv.symm_swap,
        Equiv.Perm.inv_def, Equiv.symm_swap, Equiv.Perm.coe_mul, Function.comp_apply]
    change y₀ (σ⁻¹ k) = z_comp k
    rw [hact]
    fin_cases k <;> dsimp
    · have hs : Equiv.swap (0 : Fin 3) 1 (Equiv.swap 1 2 0) = 1 := by decide
      rw [hs]; norm_num [y₀, z_comp]
    · have hs : Equiv.swap (0 : Fin 3) 1 (Equiv.swap 1 2 1) = 2 := by decide
      rw [hs]; norm_num [y₀, z_comp]
    · have hs : Equiv.swap (0 : Fin 3) 1 (Equiv.swap 1 2 2) = 0 := by decide
      rw [hs]; norm_num [y₀, z_comp]

end TransferOp

end TransferPrinciple

end Papers.arxiv_2608_18139

end
