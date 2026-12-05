module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fatma Aydogmus, Mustafa Mullahasanoglu,
   "Arithmetic selection rules in dispersionless Hamiltonian systems", arXiv:2608.11179 (v1),
   https://arxiv.org/abs/2608.11179v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Zsqrtd.GeneralizedPell
public import Mathlib.Algebra.Field.Rat
public import Papers.arxiv_2608_11179.Framework
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Arithmetic Selection Rules and the Pell Integrable Hierarchy

Formalizes Section 5 (`\label{sec:selection}`, equations `\eqref{EnrichedCharges}`–(58)) and
Section 5.1 (`\label{sec:Pell}`, equations `\eqref{newequations}`–(66)) of Fatma Aydogmus and
Mustafa Mullahasanoglu, *Arithmetic selection rules in dispersionless Hamiltonian systems*
(`arXiv:2608.11179v1`).

## Main declarations

- `Papers.arxiv_2608_11179.monomialDensity`, `Papers.arxiv_2608_11179.monomialCharge`:
  Monomial charge density $\pi^i \phi'^j$ and functional $I_{i,j}$ (`\eqref{EnrichedCharges}`).
- `Papers.arxiv_2608_11179.IsMonomialHamiltonianEOM`: Canonical evolution equations
  `\eqref{EnrichedEOM}` for $H = I_{r,s}$.
- `Papers.arxiv_2608_11179.deriv_monomialCharge_eq`: Exact time derivative $\dot{I}_{i,j}$
  along the $H = I_{r,s}$ flow (`\eqref{GeneralChargeDerivative}`).
- `Papers.arxiv_2608_11179.firstSelectionRule`,
  `Papers.arxiv_2608_11179.deriv_monomialCharge_eq_zero_of_firstSelectionRule`: First arithmetic
  selection rule (`\eqref{ExponentCondition1}`, `\eqref{ExponentCondition}`) and charge
  conservation $\dot{I}_{i,j} = 0$.
- `Papers.arxiv_2608_11179.secondSelectionRule`,
  `Papers.arxiv_2608_11179.monomialPoissonBracket_eq_zero_of_secondSelectionRule`: Second
  arithmetic selection rule (`\eqref{2ndASR}`) and mutual involution $\{I_{n,m}, I_{k,l}\} = 0$.
- `Papers.arxiv_2608_11179.firstSelectionRule_two_one_iff`,
  `Papers.arxiv_2608_11179.firstSelectionRule_two_two_iff`: Specializations $(r, s) = (2, 1)$
  and $(r, s) = (2, 2)$ (`\eqref{A2BHierarchy}`–(58)).
- `Papers.arxiv_2608_11179.pellExpI`, `Papers.arxiv_2608_11179.pellExpJ`,
  `Papers.arxiv_2608_11179.exists_unique_pellExp_of_firstSelectionRule_two_three`,
  `Papers.arxiv_2608_11179.isLiouvilleIntegrable_pellHierarchy`: Complete Diophantine
  classification via the negative Pell equation $x^2 - 3y^2 = -2$ and Liouville integrability
  of the $(r, s) = (2, 3)$ Pell hierarchy (`\eqref{newequations}`–(66)).

## Source correspondence

- `\eqref{EnrichedCharges}`, `\eqref{EnrichedHamiltonian}`: `monomialDensity`, `monomialCharge`
- `\eqref{EnrichedEOM}`: `IsMonomialHamiltonianEOM`,
  `isMonomialHamiltonianEOM_of_isHamiltonianEvolution`
- `\eqref{GeneralChargeDerivative}`: `deriv_monomialCharge_eq`
- `\eqref{ExponentCondition1}`, `\eqref{ExponentCondition}`: `firstSelectionRule`,
  `deriv_monomialCharge_eq_zero_of_firstSelectionRule`
- `\eqref{2ndASR}`: `secondSelectionRule`,
  `monomialPoissonBracket_eq_zero_of_secondSelectionRule`
- `\eqref{A2BHierarchy}`–(58): `firstSelectionRule_two_one_iff`,
  `monomialPoissonBracket_two_one_eq_zero`, `firstSelectionRule_two_two_iff`,
  `monomialPoissonBracket_two_two_eq_zero`
- `\eqref{newequations}`–(66): `isMonomialHamiltonianEOM_two_three`,
  `firstSelectionRule_two_three_iff_isGenPellSolution`, `pellExpI`, `pellExpJ`,
  `exists_unique_pellExp_of_firstSelectionRule_two_three`, `isLiouvilleIntegrable_pellHierarchy`

## Formalization Notes

Intermediate equation (49) (line 536) displays an erroneous prefactor in the flux bracket; see
`Papers.arxiv_2608_11179.ErrataCounterexamples`. The deduced second selection rule
`\eqref{2ndASR}` is exact. In Section 5.1 (line 617), the 8th $(y, x)$ pair prints $7933$
instead of $2 \cdot 3977 - 1 = 7953$; `pellSol_first_eight` records the exact value $(7953, 13775)$.
-/

public section

namespace Papers.arxiv_2608_11179

open MeasureTheory intervalIntegral

/-! ### 1. Enriched Monomial Charges and Canonical Equations -/

/-- Enriched monomial charge density $\mathcal{I}_{i,j}(\pi, \phi') = \pi^i \phi'^j$
(`\eqref{EnrichedCharges}`). -/
@[expose] def monomialDensity (i j : ℕ) (p : ℝ × ℝ) : ℝ :=
  p.1 ^ i * p.2 ^ j

/-- Definitional unfolding of `monomialDensity`. -/
theorem monomialDensity_def (i j : ℕ) (p : ℝ × ℝ) :
    monomialDensity i j p = p.1 ^ i * p.2 ^ j := rfl

/-- Pointwise evaluation of `monomialDensity`. -/
@[simp]
theorem monomialDensity_apply (i j : ℕ) (u v : ℝ) :
    monomialDensity i j (u, v) = u ^ i * v ^ j := rfl

/-- Every monomial charge density $(u, v) \mapsto u^i v^j$ is $C^\infty$ smooth. -/
theorem contDiff_monomialDensity (i j : ℕ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (monomialDensity i j) :=
  (contDiff_fst.pow i).mul (contDiff_snd.pow j)

/-- Enriched monomial charge functional $I_{i,j}[\phi, \pi] = \int_0^L \pi(x)^i \phi'(x)^j\,dx$
(`\eqref{EnrichedCharges}`). -/
@[expose] noncomputable def monomialCharge (L : ℝ) (i j : ℕ) (φ π : ℝ → ℝ) : ℝ :=
  chargeFunctional L (monomialDensity i j) φ π

/-- Definitional unfolding of `monomialCharge`. -/
theorem monomialCharge_def (L : ℝ) (i j : ℕ) (φ π : ℝ → ℝ) :
    monomialCharge L i j φ π = ∫ x in (0 : ℝ)..L, π x ^ i * dx φ x ^ j := rfl

private lemma deriv_monomialDensity_fst (i j : ℕ) (u v : ℝ) :
    deriv (fun a ↦ monomialDensity i j (a, v)) u = (i : ℝ) * u ^ (i - 1) * v ^ j := by
  have hd : HasDerivAt (fun a : ℝ ↦ a ^ i * v ^ j) ((i : ℝ) * u ^ (i - 1) * v ^ j) u :=
    (hasDerivAt_pow i u).mul_const (v ^ j)
  exact hd.deriv

private lemma deriv_monomialDensity_snd (i j : ℕ) (u v : ℝ) :
    deriv (fun b ↦ monomialDensity i j (u, b)) v = (j : ℝ) * u ^ i * v ^ (j - 1) := by
  have hd : HasDerivAt (fun b : ℝ ↦ u ^ i * b ^ j) ((j : ℝ) * u ^ i * v ^ (j - 1)) v := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using (hasDerivAt_pow j v).const_mul (u ^ i)
  exact hd.deriv

private lemma dx_monomial_pair {a b : ℕ} {u v : ℝ → ℝ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (x : ℝ) :
    dx (fun y ↦ u y ^ a * v y ^ b) x =
      (a : ℝ) * u x ^ (a - 1) * dx u x * v x ^ b +
        (b : ℝ) * u x ^ a * v x ^ (b - 1) * dx v x := by
  have hdu : HasDerivAt (fun y ↦ u y ^ a) ((a : ℝ) * u x ^ (a - 1) * dx u x) x := by
    rw [dx_def]
    exact (hasDerivAt_pow a (u x)).comp x ((hu.differentiable one_ne_zero x).hasDerivAt)
  have hdv : HasDerivAt (fun y ↦ v y ^ b) ((b : ℝ) * v x ^ (b - 1) * dx v x) x := by
    rw [dx_def]
    exact (hasDerivAt_pow b (v x)).comp x ((hv.differentiable one_ne_zero x).hasDerivAt)
  have hmul : deriv (fun y ↦ u y ^ a * v y ^ b) x =
      (a : ℝ) * u x ^ (a - 1) * dx u x * v x ^ b +
        u x ^ a * ((b : ℝ) * v x ^ (b - 1) * dx v x) := (hdu.mul hdv).deriv
  rw [dx_def, hmul]
  ring

/-- Variational derivative $\delta I_{i,j}/\delta \pi(x) = i \pi(x)^{i-1} \phi'(x)^j$. -/
theorem varDerivPi_monomialDensity (i j : ℕ) (φ π : ℝ → ℝ) (x : ℝ) :
    varDerivPi (monomialDensity i j) φ π x = (i : ℝ) * π x ^ (i - 1) * dx φ x ^ j := by
  rw [varDerivPi_def, deriv_monomialDensity_fst]

/-- Variational derivative $\delta I_{i,j}/\delta \phi(x) = -\frac{d}{dx}(j \pi^i \phi'^{j-1})$
expanded on $C^1$ fields $(\pi, \phi')$. -/
theorem varDerivPhi_monomialDensity {i j : ℕ} {φ π : ℝ → ℝ}
    (hπ : ContDiff ℝ 1 π) (hv : ContDiff ℝ 1 (dx φ)) (x : ℝ) :
    varDerivPhi (monomialDensity i j) φ π x =
      -((j : ℝ) * ((i : ℝ) * π x ^ (i - 1) * dx π x * dx φ x ^ (j - 1) +
        ((j - 1 : ℕ) : ℝ) * π x ^ i * dx φ x ^ (j - 2) * dx (dx φ) x)) := by
  rw [varDerivPhi_def]
  congr 1
  have heq : (fun y ↦ deriv (fun b ↦ monomialDensity i j (π y, b)) (dx φ y)) =
      fun y ↦ (j : ℝ) * (π y ^ i * dx φ y ^ (j - 1)) := by
    ext y
    rw [deriv_monomialDensity_snd]
    ring
  have hd : HasDerivAt (fun y ↦ (j : ℝ) * (π y ^ i * dx φ y ^ (j - 1)))
      ((j : ℝ) * dx (fun y ↦ π y ^ i * dx φ y ^ (j - 1)) x) x := by
    rw [dx_def]
    exact (((hπ.pow i).mul (hv.pow (j - 1))).differentiable one_ne_zero x).hasDerivAt.const_mul _
  have hj2 : j - 1 - 1 = j - 2 := by omega
  rw [heq, dx_def, hd.deriv, dx_monomial_pair hπ hv x, hj2]

/-- Canonical Hamilton equations `\eqref{EnrichedEOM}` for Hamiltonian $H = I_{r,s}$:
$\pi_t = s[\pi^r \phi'^{s-1}]_x$ and $(\phi')_t = r[\pi^{r-1} \phi'^s]_x$. -/
def IsMonomialHamiltonianEOM (r s : ℕ) (φ π : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t : ℝ,
    dt π x t = (s : ℝ) * dx (fun y ↦ π y t ^ r * dx2 φ y t ^ (s - 1)) x ∧
    dt (dx2 φ) x t = (r : ℝ) * dx (fun y ↦ π y t ^ (r - 1) * dx2 φ y t ^ s) x

/-- Definitional equivalence for `IsMonomialHamiltonianEOM`. -/
theorem isMonomialHamiltonianEOM_iff (r s : ℕ) (φ π : ℝ → ℝ → ℝ) :
    IsMonomialHamiltonianEOM r s φ π ↔
      ∀ x t : ℝ,
        dt π x t = (s : ℝ) * dx (fun y ↦ π y t ^ r * dx2 φ y t ^ (s - 1)) x ∧
        dt (dx2 φ) x t = (r : ℝ) * dx (fun y ↦ π y t ^ (r - 1) * dx2 φ y t ^ s) x := Iff.rfl

/-- Any $C^2$ canonical solution $(\phi, \pi)$ of Hamilton's equations for $H = I_{r,s}$
satisfies `\eqref{EnrichedEOM}`. -/
theorem isMonomialHamiltonianEOM_of_isHamiltonianEvolution {r s : ℕ} {φ π : ℝ → ℝ → ℝ}
    (hφ : ContDiff ℝ 2 (Function.uncurry φ)) (hπ : ContDiff ℝ 2 (Function.uncurry π))
    (heom : IsHamiltonianEvolution (monomialDensity r s) φ π) :
    IsMonomialHamiltonianEOM r s φ π := by
  have hhydro := isHydrodynamicSystem_of_isHamiltonianEvolution hφ heom
  intro x t
  have hu_cd : ContDiff ℝ 1 (fun y ↦ π y t) :=
    (hπ.of_le one_le_two).comp (contDiff_id.prodMk contDiff_const)
  have hv_cd : ContDiff ℝ 1 (fun y ↦ dx2 φ y t) := by
    have h1 : (fun y ↦ dx2 φ y t) = fun y ↦ fderiv ℝ (Function.uncurry φ) (y, t) (1, 0) := by
      ext y
      have hfg := (hφ.differentiable two_ne_zero (y, t)).hasFDerivAt
      rw [dx2_def]
      exact (hfg.comp_hasDerivAt y ((hasDerivAt_id' y).prodMk (hasDerivAt_const y t))).deriv
    rw [h1]
    exact ((hφ.fderiv_right (m := 1) (by decide)).comp
      (contDiff_id.prodMk contDiff_const)).clm_apply contDiff_const
  obtain ⟨h1, h2⟩ := hhydro x t
  refine ⟨?_, ?_⟩
  · have hrew : (fun y ↦ deriv (fun b ↦ monomialDensity r s (π y t, b)) (dx2 φ y t)) =
        fun y ↦ (s : ℝ) * (π y t ^ r * dx2 φ y t ^ (s - 1)) := by
      ext y; rw [deriv_monomialDensity_snd]; ring
    have hd : HasDerivAt (fun y ↦ (s : ℝ) * (π y t ^ r * dx2 φ y t ^ (s - 1)))
        ((s : ℝ) * dx (fun y ↦ π y t ^ r * dx2 φ y t ^ (s - 1)) x) x := by
      rw [dx_def]
      exact (((hu_cd.pow r).mul (hv_cd.pow (s - 1))).differentiable
        one_ne_zero x).hasDerivAt.const_mul _
    rw [h1, hrew, dx_def, hd.deriv]
  · have hrew : (fun y ↦ deriv (fun a ↦ monomialDensity r s (a, dx2 φ y t)) (π y t)) =
        fun y ↦ (r : ℝ) * (π y t ^ (r - 1) * dx2 φ y t ^ s) := by
      ext y; rw [deriv_monomialDensity_fst]; ring
    have hd : HasDerivAt (fun y ↦ (r : ℝ) * (π y t ^ (r - 1) * dx2 φ y t ^ s))
        ((r : ℝ) * dx (fun y ↦ π y t ^ (r - 1) * dx2 φ y t ^ s) x) x := by
      rw [dx_def]
      exact (((hu_cd.pow (r - 1)).mul (hv_cd.pow s)).differentiable
        one_ne_zero x).hasDerivAt.const_mul _
    rw [h2, hrew, dx_def, hd.deriv]

/-! ### 2. Exact Charge Time-Derivative Identity and First Selection Rule -/

private lemma contDiff_slice_pi {π : ℝ → ℝ → ℝ} (hπ : ContDiff ℝ 2 (Function.uncurry π)) (t : ℝ) :
    ContDiff ℝ 1 (fun y ↦ π y t) :=
  (hπ.of_le one_le_two).comp (contDiff_id.prodMk contDiff_const)

private lemma contDiff_slice_dx2 {φ : ℝ → ℝ → ℝ}
    (hφ : ContDiff ℝ 2 (Function.uncurry φ)) (t : ℝ) :
    ContDiff ℝ 1 (fun y ↦ dx2 φ y t) := by
  have h1 : (fun y ↦ dx2 φ y t) = fun y ↦ fderiv ℝ (Function.uncurry φ) (y, t) (1, 0) := by
    ext y
    have hfg := (hφ.differentiable two_ne_zero (y, t)).hasFDerivAt
    rw [dx2_def]
    exact (hfg.comp_hasDerivAt y ((hasDerivAt_id' y).prodMk (hasDerivAt_const y t))).deriv
  rw [h1]
  exact ((hφ.fderiv_right (m := 1) (by decide)).comp
    (contDiff_id.prodMk contDiff_const)).clm_apply contDiff_const

/-- **Exact charge time-derivative identity** (`\eqref{GeneralChargeDerivative}`): for
$i, j, r, s \ge 1$ along a $C^2$ solution of the $H = I_{r,s}$ flow,
$\frac{d}{dt} I_{i,j} = \int_0^L \pi^{i+r-2} \phi'^{j+s-2}
[r(is + jr - j)\pi'\phi' + s(is + jr - i)\pi\phi'']\,dx$. -/
theorem deriv_monomialCharge_eq {L : ℝ} {i j r s : ℕ}
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hr : 1 ≤ r) (hs : 1 ≤ s)
    {φ π : ℝ → ℝ → ℝ} (hφ : ContDiff ℝ 2 (Function.uncurry φ))
    (hπ : ContDiff ℝ 2 (Function.uncurry π))
    (heom : IsHamiltonianEvolution (monomialDensity r s) φ π) (t₀ : ℝ) :
    deriv (fun t ↦ monomialCharge L i j (fun x ↦ φ x t) (fun x ↦ π x t)) t₀ =
      ∫ x in (0 : ℝ)..L,
        π x t₀ ^ (i + r - 2) * dx2 φ x t₀ ^ (j + s - 2) *
          ((r : ℝ) * ((i : ℝ) * s + j * r - j) * dx2 π x t₀ * dx2 φ x t₀ +
           (s : ℝ) * ((i : ℝ) * s + j * r - i) * π x t₀ * dx (fun y ↦ dx2 φ y t₀) x) := by
  have hmon := isMonomialHamiltonianEOM_of_isHamiltonianEvolution hφ hπ heom
  have hfun : (fun t ↦ monomialCharge L i j (fun x ↦ φ x t) (fun x ↦ π x t)) =
      fun t ↦ chargeFunctional L (monomialDensity i j) (fun x ↦ φ x t) (fun x ↦ π x t) := rfl
  rw [hfun, (hasDerivAt_chargeFunctional (contDiff_monomialDensity i j 1) hφ hπ t₀).deriv]
  congr 1 with x
  obtain ⟨hdtπ, hdtv⟩ := hmon x t₀
  have hu_cd := contDiff_slice_pi hπ t₀
  have hv_cd := contDiff_slice_dx2 hφ t₀
  rw [deriv_monomialDensity_fst, deriv_monomialDensity_snd, hdtπ, hdtv,
    dx_monomial_pair hu_cd hv_cd x, dx_monomial_pair hu_cd hv_cd x]
  have hp1 : π x t₀ ^ (i - 1) * π x t₀ ^ (r - 1) = π x t₀ ^ (i + r - 2) := by
    rw [← pow_add]; congr 1; omega
  have hp2 : π x t₀ ^ (i - 1) * π x t₀ ^ r = π x t₀ ^ (i + r - 2) * π x t₀ := by
    rw [← pow_add, ← pow_succ]; congr 1; omega
  have hp4 : π x t₀ ^ i * π x t₀ ^ (r - 1) = π x t₀ ^ (i + r - 2) * π x t₀ := by
    rw [← pow_add, ← pow_succ]; congr 1; omega
  have hq2 : dx2 φ x t₀ ^ j * dx2 φ x t₀ ^ (s - 1) = dx2 φ x t₀ ^ (j + s - 2) * dx2 φ x t₀ := by
    rw [← pow_add, ← pow_succ]; congr 1; omega
  have hq3 : dx2 φ x t₀ ^ (j - 1) * dx2 φ x t₀ ^ (s - 1) = dx2 φ x t₀ ^ (j + s - 2) := by
    rw [← pow_add]; congr 1; omega
  have hq4 : dx2 φ x t₀ ^ (j - 1) * dx2 φ x t₀ ^ s = dx2 φ x t₀ ^ (j + s - 2) * dx2 φ x t₀ := by
    rw [← pow_add, ← pow_succ]; congr 1; omega
  have hcr : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub hr]; simp
  have hcs : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by rw [Nat.cast_sub hs]; simp
  have hdxπ : dx (fun y ↦ π y t₀) x = dx2 π x t₀ := rfl
  rw [hcr, hcs, hdxπ]
  have hterm_s : ((s : ℝ) - 1) * (dx2 φ x t₀ ^ j * dx2 φ x t₀ ^ (s - 2)) =
      ((s : ℝ) - 1) * dx2 φ x t₀ ^ (j + s - 2) := by
    by_cases hs2 : 2 ≤ s
    · congr 1; rw [← pow_add]; congr 1; omega
    · have hs1 : s = 1 := by omega
      subst hs1; simp
  have hterm_r : ((r : ℝ) - 1) * (π x t₀ ^ i * π x t₀ ^ (r - 2)) =
      ((r : ℝ) - 1) * π x t₀ ^ (i + r - 2) := by
    by_cases hr2 : 2 ≤ r
    · congr 1; rw [← pow_add]; congr 1; omega
    · have hr1 : r = 1 := by omega
      subst hr1; simp
  calc
    (i : ℝ) * π x t₀ ^ (i - 1) * dx2 φ x t₀ ^ j *
      ((s : ℝ) * ((r : ℝ) * π x t₀ ^ (r - 1) * dx2 π x t₀ * dx2 φ x t₀ ^ (s - 1) +
        ((s : ℝ) - 1) * π x t₀ ^ r * dx2 φ x t₀ ^ (s - 2) * dx (fun y ↦ dx2 φ y t₀) x)) +
    (j : ℝ) * π x t₀ ^ i * dx2 φ x t₀ ^ (j - 1) *
      ((r : ℝ) * (((r : ℝ) - 1) * π x t₀ ^ (r - 2) * dx2 π x t₀ * dx2 φ x t₀ ^ s +
        (s : ℝ) * π x t₀ ^ (r - 1) * dx2 φ x t₀ ^ (s - 1) * dx (fun y ↦ dx2 φ y t₀) x))
      = (i : ℝ) * s * r * (π x t₀ ^ (i - 1) * π x t₀ ^ (r - 1)) *
          (dx2 φ x t₀ ^ j * dx2 φ x t₀ ^ (s - 1)) * dx2 π x t₀ +
        (i : ℝ) * s * (π x t₀ ^ (i - 1) * π x t₀ ^ r) *
          (((s : ℝ) - 1) * (dx2 φ x t₀ ^ j * dx2 φ x t₀ ^ (s - 2))) *
          dx (fun y ↦ dx2 φ y t₀) x +
        (j : ℝ) * r * (((r : ℝ) - 1) * (π x t₀ ^ i * π x t₀ ^ (r - 2))) *
          (dx2 φ x t₀ ^ (j - 1) * dx2 φ x t₀ ^ s) * dx2 π x t₀ +
        (j : ℝ) * r * s * (π x t₀ ^ i * π x t₀ ^ (r - 1)) *
          (dx2 φ x t₀ ^ (j - 1) * dx2 φ x t₀ ^ (s - 1)) * dx (fun y ↦ dx2 φ y t₀) x := by
          ring
    _ = π x t₀ ^ (i + r - 2) * dx2 φ x t₀ ^ (j + s - 2) *
          ((r : ℝ) * ((i : ℝ) * s + j * r - j) * dx2 π x t₀ * dx2 φ x t₀ +
           (s : ℝ) * ((i : ℝ) * s + j * r - i) * π x t₀ * dx (fun y ↦ dx2 φ y t₀) x) := by
          rw [hp1, hp2, hp4, hq2, hq3, hq4, hterm_s, hterm_r]
          ring

/-- **First Arithmetic Selection Rule** (`\eqref{ExponentCondition1}`, `\eqref{ExponentCondition}`):
$\frac{r(is + jr - j)}{i + r - 1} = \frac{s(is + jr - i)}{j + s - 1}$. -/
def firstSelectionRule (r s i j : ℕ) : Prop :=
  (r * (i * s + j * r - j) : ℚ) / (i + r - 1) =
    (s * (i * s + j * r - i) : ℚ) / (j + s - 1)

/-- Definitional unfolding of `firstSelectionRule`. -/
theorem firstSelectionRule_def (r s i j : ℕ) :
    firstSelectionRule r s i j ↔
      (r * (i * s + j * r - j) : ℚ) / (i + r - 1) =
        (s * (i * s + j * r - i) : ℚ) / (j + s - 1) := Iff.rfl

/-- Cleared-denominator equivalence for `firstSelectionRule` over $\mathbb{Z}$. -/
theorem firstSelectionRule_iff_int {r s i j : ℕ} (hir : 2 ≤ i + r) (hjs : 2 ≤ j + s) :
    firstSelectionRule r s i j ↔
      (r : ℤ) * ((i : ℤ) * s + j * r - j) * (j + s - 1) =
        (s : ℤ) * ((i : ℤ) * s + j * r - i) * (i + r - 1) := by
  rw [firstSelectionRule_def]
  have h1 : (i : ℚ) + r - 1 ≠ 0 := by
    have : (2 : ℚ) ≤ (i : ℚ) + r := by exact_mod_cast hir
    linarith
  have h2 : (j : ℚ) + s - 1 ≠ 0 := by
    have : (2 : ℚ) ≤ (j : ℚ) + s := by exact_mod_cast hjs
    linarith
  rw [div_eq_div_iff h1 h2]
  exact_mod_cast Iff.rfl

/-- Cleared-denominator equivalence for `firstSelectionRule` over $\mathbb{N}$. -/
theorem firstSelectionRule_iff_nat {r s i j : ℕ}
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hr : 1 ≤ r) (hs : 1 ≤ s) :
    firstSelectionRule r s i j ↔
      r * (i * s + j * r - j) * (j + s - 1) = s * (i * s + j * r - i) * (i + r - 1) := by
  rw [firstSelectionRule_iff_int (by omega) (by omega)]
  have hj_le : j ≤ i * s + j * r := by nlinarith
  have hi_le : i ≤ i * s + j * r := by nlinarith
  have hsub1 : ((i * s + j * r - j : ℕ) : ℤ) = (i : ℤ) * s + j * r - j := by
    rw [Nat.cast_sub hj_le]; push_cast; ring
  have hsub2 : ((i * s + j * r - i : ℕ) : ℤ) = (i : ℤ) * s + j * r - i := by
    rw [Nat.cast_sub hi_le]; push_cast; ring
  have hsub3 : ((i + r - 1 : ℕ) : ℤ) = (i : ℤ) + r - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hsub4 : ((j + s - 1 : ℕ) : ℤ) = (j : ℤ) + s - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  constructor <;> intro h
  · have h' : (((r * (i * s + j * r - j) * (j + s - 1) : ℕ) : ℤ)) =
        ((s * (i * s + j * r - i) * (i + r - 1) : ℕ) : ℤ) := by
      push_cast [hsub1, hsub2, hsub3, hsub4]
      exact h
    exact Nat.cast_injective h'
  · have hz := congrArg (fun n : ℕ ↦ (n : ℤ)) h
    push_cast [hsub1, hsub2, hsub3, hsub4] at hz
    exact hz

/-- **Exact conservation from the first selection rule**: for $i, j, r, s \ge 1$ satisfying
`firstSelectionRule r s i j`, the monomial charge $I_{i,j}$ is conserved ($\frac{d}{dt}I_{i,j}=0$)
on $L$-periodic $C^2$ solutions of $H = I_{r,s}$. -/
theorem deriv_monomialCharge_eq_zero_of_firstSelectionRule {L : ℝ} {i j r s : ℕ}
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hsel : firstSelectionRule r s i j)
    {φ π : ℝ → ℝ → ℝ} (hφ : ContDiff ℝ 2 (Function.uncurry φ))
    (hπ : ContDiff ℝ 2 (Function.uncurry π))
    (hφ_per : ∀ t : ℝ, Function.Periodic (fun x ↦ φ x t) L)
    (hπ_per : ∀ t : ℝ, Function.Periodic (fun x ↦ π x t) L)
    (heom : IsHamiltonianEvolution (monomialDensity r s) φ π) (t₀ : ℝ) :
    deriv (fun t ↦ monomialCharge L i j (fun x ↦ φ x t) (fun x ↦ π x t)) t₀ = 0 := by
  have hpoly_int := (firstSelectionRule_iff_int (by omega) (by omega)).mp hsel
  have hpoly : (r : ℝ) * ((i : ℝ) * s + j * r - j) * ((j : ℝ) + s - 1) =
      (s : ℝ) * ((i : ℝ) * s + j * r - i) * ((i : ℝ) + r - 1) := by
    exact_mod_cast hpoly_int
  have hjs_ne : ((j : ℝ) + s - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ (j : ℝ) + s := by exact_mod_cast (show 2 ≤ j + s by omega)
    linarith
  rw [deriv_monomialCharge_eq hi hj hr hs hφ hπ heom t₀]
  have hu_cd := contDiff_slice_pi hπ t₀
  have hv_cd := contDiff_slice_dx2 hφ t₀
  have hv_per : Function.Periodic (fun x ↦ dx2 φ x t₀) L := by
    intro x
    change dx2 φ (x + L) t₀ = dx2 φ x t₀
    rw [dx2_def, dx2_def]
    have hshift : (fun y ↦ φ y t₀) = fun y ↦ φ (y + L) t₀ := funext fun y ↦ (hφ_per t₀ y).symm
    conv_rhs => rw [hshift]
    have hd0 : HasDerivAt (fun y ↦ φ y t₀) (deriv (fun y ↦ φ y t₀) (x + L)) (x + L) :=
      ((contDiff_slice_pi hφ t₀).differentiable one_ne_zero (x + L)).hasDerivAt
    exact ((hd0.comp x ((hasDerivAt_id' x).add_const L)).congr_deriv (mul_one _)).deriv.symm
  let Φ : ℝ × ℝ → ℝ := fun p ↦ p.1 ^ (i + r - 1) * p.2 ^ (j + s - 1)
  have hΦ_cd : ContDiff ℝ 1 Φ := (contDiff_fst.pow (i + r - 1)).mul (contDiff_snd.pow (j + s - 1))
  have hzero := integral_comp_dx_eq_zero_of_periodic hΦ_cd hu_cd hv_cd (hπ_per t₀) hv_per
  have hpt : ∀ x : ℝ,
      π x t₀ ^ (i + r - 2) * dx2 φ x t₀ ^ (j + s - 2) *
        ((r : ℝ) * ((i : ℝ) * s + j * r - j) * dx2 π x t₀ * dx2 φ x t₀ +
         (s : ℝ) * ((i : ℝ) * s + j * r - i) * π x t₀ * dx (fun y ↦ dx2 φ y t₀) x) =
      (((s : ℝ) * ((i : ℝ) * s + j * r - i)) / ((j : ℝ) + s - 1)) *
        dx (fun y ↦ Φ (π y t₀, dx2 φ y t₀)) x := by
    intro x
    dsimp only [Φ]
    rw [dx_monomial_pair hu_cd hv_cd x]
    have hp : π x t₀ ^ (i + r - 1 - 1) = π x t₀ ^ (i + r - 2) := by congr 1
    have hq : dx2 φ x t₀ ^ (j + s - 1 - 1) = dx2 φ x t₀ ^ (j + s - 2) := by congr 1
    have hp' : π x t₀ ^ (i + r - 1) = π x t₀ ^ (i + r - 2) * π x t₀ := by
      rw [← pow_succ]; congr 1; omega
    have hq' : dx2 φ x t₀ ^ (j + s - 1) = dx2 φ x t₀ ^ (j + s - 2) * dx2 φ x t₀ := by
      rw [← pow_succ]; congr 1; omega
    have hci : ((i + r - 1 : ℕ) : ℝ) = (i : ℝ) + r - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hcj : ((j + s - 1 : ℕ) : ℝ) = (j : ℝ) + s - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hdxπ : dx (fun y ↦ π y t₀) x = dx2 π x t₀ := rfl
    rw [hp, hq]
    rw [hp', hq', hci, hcj, hdxπ]
    field_simp [hjs_ne]
    linear_combination (π x t₀ ^ (i + r - 2) * dx2 φ x t₀ ^ (j + s - 2) *
      dx2 π x t₀ * dx2 φ x t₀) * hpoly
  simp_rw [hpt]
  rw [intervalIntegral.integral_const_mul, hzero, mul_zero]

/-! ### 3. Second Arithmetic Selection Rule and Mutual Involution -/

/-- **Second Arithmetic Selection Rule** (`\eqref{2ndASR}`):
$\frac{(m - l) n k}{n + k - 1} = \frac{m(m - 1)k - l(l - 1)n}{m + l - 1}$. -/
def secondSelectionRule (n m k l : ℕ) : Prop :=
  (((m : ℤ) - l) * n * k : ℚ) / (n + k - 1) =
    (((m : ℤ) * (m - 1) * k - l * (l - 1) * n : ℤ) : ℚ) / (m + l - 1)

/-- Definitional unfolding of `secondSelectionRule`. -/
theorem secondSelectionRule_def (n m k l : ℕ) :
    secondSelectionRule n m k l ↔
      (((m : ℤ) - l) * n * k : ℚ) / (n + k - 1) =
        (((m : ℤ) * (m - 1) * k - l * (l - 1) * n : ℤ) : ℚ) / (m + l - 1) := Iff.rfl

/-- Cleared-denominator polynomial equivalence for `secondSelectionRule` over $\mathbb{Z}$. -/
theorem secondSelectionRule_iff_int {n m k l : ℕ} (hnk : 2 ≤ n + k) (hml : 2 ≤ m + l) :
    secondSelectionRule n m k l ↔
      ((m : ℤ) - l) * n * k * (m + l - 1) =
        ((m : ℤ) * (m - 1) * k - l * (l - 1) * n) * (n + k - 1) := by
  rw [secondSelectionRule_def]
  have h1 : (n : ℚ) + k - 1 ≠ 0 := by
    have : (2 : ℚ) ≤ (n : ℚ) + k := by exact_mod_cast hnk
    linarith
  have h2 : (m : ℚ) + l - 1 ≠ 0 := by
    have : (2 : ℚ) ≤ (m : ℚ) + l := by exact_mod_cast hml
    linarith
  rw [div_eq_div_iff h1 h2]
  exact_mod_cast Iff.rfl

/-- Exact pointwise formula for the Poisson bracket integrand of two monomial densities
$\pi^n \phi'^m$ and $\pi^k \phi'^l$ for $n, m, k, l \ge 1$. -/
theorem monomialPoissonBracket_integrand_eq {n m k l : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hk : 1 ≤ k) (hl : 1 ≤ l)
    {φ π : ℝ → ℝ} (hπ : ContDiff ℝ 1 π) (hv : ContDiff ℝ 1 (dx φ)) (x : ℝ) :
    varDerivPhi (monomialDensity n m) φ π x * varDerivPi (monomialDensity k l) φ π x -
      varDerivPi (monomialDensity n m) φ π x * varDerivPhi (monomialDensity k l) φ π x =
      -(π x ^ (n + k - 2) * dx φ x ^ (m + l - 2) *
        (((m : ℝ) - l) * n * k * dx π x * dx φ x +
         ((m : ℝ) * (m - 1) * k - l * (l - 1) * n) * π x * dx (dx φ) x)) := by
  rw [varDerivPhi_monomialDensity hπ hv x, varDerivPi_monomialDensity k l φ π x,
    varDerivPi_monomialDensity n m φ π x, varDerivPhi_monomialDensity hπ hv x]
  have hp1 : π x ^ (n - 1) * π x ^ (k - 1) = π x ^ (n + k - 2) := by
    rw [← pow_add]; congr 1; omega
  have hp2 : π x ^ n * π x ^ (k - 1) = π x ^ (n + k - 2) * π x := by
    rw [← pow_add, ← pow_succ]; congr 1; omega
  have hp3 : π x ^ (n - 1) * π x ^ k = π x ^ (n + k - 2) * π x := by
    rw [← pow_add, ← pow_succ]; congr 1; omega
  have hq1 : dx φ x ^ (m - 1) * dx φ x ^ l = dx φ x ^ (m + l - 2) * dx φ x := by
    rw [← pow_add, ← pow_succ]; congr 1; omega
  have hq3 : dx φ x ^ m * dx φ x ^ (l - 1) = dx φ x ^ (m + l - 2) * dx φ x := by
    rw [← pow_add, ← pow_succ]; congr 1; omega
  have hcm : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm]; simp
  have hcl : ((l - 1 : ℕ) : ℝ) = (l : ℝ) - 1 := by rw [Nat.cast_sub hl]; simp
  rw [hcm, hcl]
  have hterm_m : ((m : ℝ) - 1) * (dx φ x ^ (m - 2) * dx φ x ^ l) =
      ((m : ℝ) - 1) * dx φ x ^ (m + l - 2) := by
    by_cases hm2 : 2 ≤ m
    · congr 1; rw [← pow_add]; congr 1; omega
    · have hm1 : m = 1 := by omega
      subst hm1; simp
  have hterm_l : ((l : ℝ) - 1) * (dx φ x ^ m * dx φ x ^ (l - 2)) =
      ((l : ℝ) - 1) * dx φ x ^ (m + l - 2) := by
    by_cases hl2 : 2 ≤ l
    · congr 1; rw [← pow_add]; congr 1; omega
    · have hl1 : l = 1 := by omega
      subst hl1; simp
  calc
    -((m : ℝ) * ((n : ℝ) * π x ^ (n - 1) * dx π x * dx φ x ^ (m - 1) +
        ((m : ℝ) - 1) * π x ^ n * dx φ x ^ (m - 2) * dx (dx φ) x)) *
      ((k : ℝ) * π x ^ (k - 1) * dx φ x ^ l) -
    (n : ℝ) * π x ^ (n - 1) * dx φ x ^ m *
      (-((l : ℝ) * ((k : ℝ) * π x ^ (k - 1) * dx π x * dx φ x ^ (l - 1) +
        ((l : ℝ) - 1) * π x ^ k * dx φ x ^ (l - 2) * dx (dx φ) x)))
      = -(m : ℝ) * n * k * (π x ^ (n - 1) * π x ^ (k - 1)) *
          (dx φ x ^ (m - 1) * dx φ x ^ l) * dx π x -
        (m : ℝ) * k * (π x ^ n * π x ^ (k - 1)) *
          (((m : ℝ) - 1) * (dx φ x ^ (m - 2) * dx φ x ^ l)) * dx (dx φ) x +
        (n : ℝ) * l * k * (π x ^ (n - 1) * π x ^ (k - 1)) *
          (dx φ x ^ m * dx φ x ^ (l - 1)) * dx π x +
        (n : ℝ) * l * (π x ^ (n - 1) * π x ^ k) *
          (((l : ℝ) - 1) * (dx φ x ^ m * dx φ x ^ (l - 2))) * dx (dx φ) x := by ring
    _ = -(π x ^ (n + k - 2) * dx φ x ^ (m + l - 2) *
          (((m : ℝ) - l) * n * k * dx π x * dx φ x +
           ((m : ℝ) * (m - 1) * k - l * (l - 1) * n) * π x * dx (dx φ) x)) := by
          rw [hp1, hp2, hp3, hq1, hq3, hterm_m, hterm_l]
          ring

/-- **Mutual involution from the second selection rule**: for $n, m, k, l \ge 1$ satisfying
`secondSelectionRule n m k l`, the monomial functionals $I_{n,m}$ and $I_{k,l}$ commute in the
functional Poisson bracket ($\{I_{n,m}, I_{k,l}\} = 0$) on $L$-periodic fields. -/
theorem monomialPoissonBracket_eq_zero_of_secondSelectionRule {L : ℝ} {n m k l : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hsel : secondSelectionRule n m k l) {φ π : ℝ → ℝ}
    (hπ : ContDiff ℝ 1 π) (hv : ContDiff ℝ 1 (dx φ))
    (hπ_per : Function.Periodic π L) (hv_per : Function.Periodic (dx φ) L) :
    functionalPoissonBracket L (monomialDensity n m) (monomialDensity k l) φ π = 0 := by
  have hpoly_int := (secondSelectionRule_iff_int (by omega) (by omega)).mp hsel
  have hpoly : ((m : ℝ) - l) * n * k * ((m : ℝ) + l - 1) =
      ((m : ℝ) * (m - 1) * k - l * (l - 1) * n) * ((n : ℝ) + k - 1) := by
    exact_mod_cast hpoly_int
  have hnk_ne : ((n : ℝ) + k - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) + k := by exact_mod_cast (show 2 ≤ n + k by omega)
    linarith
  let c : ℝ := (((m : ℝ) - l) * n * k) / ((n : ℝ) + k - 1)
  let Φ : ℝ × ℝ → ℝ := fun p ↦ -c * (p.1 ^ (n + k - 1) * p.2 ^ (m + l - 1))
  have hΦ_cd : ContDiff ℝ 1 Φ :=
    contDiff_const.mul ((contDiff_fst.pow (n + k - 1)).mul (contDiff_snd.pow (m + l - 1)))
  refine functionalPoissonBracket_eq_zero_of_flux hΦ_cd hπ hv hπ_per hv_per fun x ↦ ?_
  rw [monomialPoissonBracket_integrand_eq hn hm hk hl hπ hv x]
  dsimp only [Φ]
  have hd : dx (fun y ↦ -c * (π y ^ (n + k - 1) * dx φ y ^ (m + l - 1))) x =
      -c * dx (fun y ↦ π y ^ (n + k - 1) * dx φ y ^ (m + l - 1)) x := by
    rw [dx_def, dx_def]
    exact (((hπ.pow (n + k - 1)).mul (hv.pow (m + l - 1))).differentiable
      one_ne_zero x).hasDerivAt.const_mul _ |>.deriv
  rw [hd, dx_monomial_pair hπ hv x]
  have hp : π x ^ (n + k - 1 - 1) = π x ^ (n + k - 2) := by congr 1
  have hq : dx φ x ^ (m + l - 1 - 1) = dx φ x ^ (m + l - 2) := by congr 1
  have hp' : π x ^ (n + k - 1) = π x ^ (n + k - 2) * π x := by
    rw [← pow_succ]; congr 1; omega
  have hq' : dx φ x ^ (m + l - 1) = dx φ x ^ (m + l - 2) * dx φ x := by
    rw [← pow_succ]; congr 1; omega
  have hcn : ((n + k - 1 : ℕ) : ℝ) = (n : ℝ) + k - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hcm : ((m + l - 1 : ℕ) : ℝ) = (m : ℝ) + l - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hp, hq]
  rw [hp', hq', hcn, hcm]
  dsimp only [c]
  field_simp [hnk_ne]
  linear_combination (π x ^ (n + k - 2) * dx φ x ^ (m + l - 2) * π x * dx (dx φ) x) * hpoly

/-! ### 4. Specializations: $(r, s) = (2, 1)$ and $(r, s) = (2, 2)$ -/

/-- For $(r, s) = (2, 1)$ and positive exponents $i, j \ge 1$, the first selection rule
holds if and only if $j = 1$ with $i$ arbitrary (`\eqref{A2BHierarchy}`). -/
theorem firstSelectionRule_two_one_iff {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    firstSelectionRule 2 1 i j ↔ j = 1 := by
  rw [firstSelectionRule_iff_int (by omega) (by omega)]
  push_cast
  constructor <;> intro h
  · have hfac : 2 * ((j : ℤ) * (j - 1)) = 0 := by linear_combination h
    have hmul : (j : ℤ) * (j - 1) = 0 := by omega
    rcases mul_eq_zero.mp hmul with hj0 | hj1 <;> omega
  · subst h; ring

/-- Any two charges $I_{n,1}$ and $I_{m,1}$ of the $(2, 1)$ hierarchy satisfy the second
selection rule (eq. (56)). -/
theorem secondSelectionRule_one_right (n m : ℕ) :
    secondSelectionRule n 1 m 1 := by
  rw [secondSelectionRule_def]
  simp

/-- Mutual involution $\{I_{n,1}, I_{m,1}\} = 0$ for the $(2, 1)$ hierarchy (eq. (56)). -/
theorem monomialPoissonBracket_two_one_eq_zero {L : ℝ} {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {φ π : ℝ → ℝ} (hπ : ContDiff ℝ 1 π) (hv : ContDiff ℝ 1 (dx φ))
    (hπ_per : Function.Periodic π L) (hv_per : Function.Periodic (dx φ) L) :
    functionalPoissonBracket L (monomialDensity n 1) (monomialDensity m 1) φ π = 0 :=
  monomialPoissonBracket_eq_zero_of_secondSelectionRule hn le_rfl hm le_rfl
    (secondSelectionRule_one_right n m) hπ hv hπ_per hv_per

/-- For $(r, s) = (2, 2)$ and positive exponents $i, j \ge 1$, the first selection rule
is equivalent to $(j - i)(j + i - 1) = 0$ (eq. (57)). -/
theorem firstSelectionRule_two_two_iff {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    firstSelectionRule 2 2 i j ↔ ((j : ℤ) - i) * ((j : ℤ) + i - 1) = 0 := by
  rw [firstSelectionRule_iff_int (by omega) (by omega)]
  push_cast
  constructor <;> intro h
  · have h2 : 2 * (((j : ℤ) - i) * ((j : ℤ) + i - 1)) = 0 := by linear_combination h
    omega
  · linear_combination 2 * h

/-- For $(r, s) = (2, 2)$ and $i, j \ge 1$, the first selection rule holds iff $i = j$
(the diagonal binomial family $I_i = \int (\pi\phi')^i\,dx$, eq. (58)). -/
theorem firstSelectionRule_two_two_iff_eq {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    firstSelectionRule 2 2 i j ↔ i = j := by
  rw [firstSelectionRule_two_two_iff hi hj, mul_eq_zero]
  omega

/-- Any two diagonal charges $I_{n,n}$ and $I_{m,m}$ satisfy the second selection rule. -/
theorem secondSelectionRule_diag (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    secondSelectionRule n n m m := by
  rw [secondSelectionRule_iff_int (by omega) (by omega)]
  ring

/-- Mutual involution $\{I_{n,n}, I_{m,m}\} = 0$ for the diagonal binomial hierarchy (eq. (58)). -/
theorem monomialPoissonBracket_two_two_eq_zero {L : ℝ} {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {φ π : ℝ → ℝ} (hπ : ContDiff ℝ 1 π) (hv : ContDiff ℝ 1 (dx φ))
    (hπ_per : Function.Periodic π L) (hv_per : Function.Periodic (dx φ) L) :
    functionalPoissonBracket L (monomialDensity n n) (monomialDensity m m) φ π = 0 :=
  monomialPoissonBracket_eq_zero_of_secondSelectionRule hn hn hm hm
    (secondSelectionRule_diag n m hn hm) hπ hv hπ_per hv_per

/-! ### 5. The Negative Pell Equation Construction $(r, s) = (2, 3)$ -/

/-- Equations of motion `\eqref{newequations}` for $(r, s) = (2, 3)$:
$\pi_t = 3[\pi^2 \phi'^2]_x$ and $(\phi')_t = 2[\pi \phi'^3]_x$. -/
theorem isMonomialHamiltonianEOM_two_three (φ π : ℝ → ℝ → ℝ) :
    IsMonomialHamiltonianEOM 2 3 φ π ↔
      ∀ x t : ℝ,
        dt π x t = 3 * dx (fun y ↦ π y t ^ 2 * dx2 φ y t ^ 2) x ∧
        dt (dx2 φ) x t = 2 * dx (fun y ↦ π y t * dx2 φ y t ^ 3) x := by
  rw [isMonomialHamiltonianEOM_iff]
  norm_num

/-- For $(r, s) = (2, 3)$ and $i, j \ge 1$, the first selection rule is equivalent to
$j^2 - j = 3(i^2 - i)$ (`\eqref{PellCondition1}`). -/
theorem firstSelectionRule_two_three_iff_int {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    firstSelectionRule 2 3 i j ↔ (j : ℤ) ^ 2 - j = 3 * ((i : ℤ) ^ 2 - i) := by
  rw [firstSelectionRule_iff_int (by omega) (by omega)]
  push_cast
  constructor <;> intro h
  · have h2 : 2 * ((j : ℤ) ^ 2 - j - 3 * ((i : ℤ) ^ 2 - i)) = 0 := by linear_combination h
    omega
  · linear_combination 2 * h

/-- Equivalence of `firstSelectionRule 2 3 i j` ($i, j \ge 1$) with the negative Pell equation
$x^2 - 3y^2 = -2$ for $x = 2j - 1$, $y = 2i - 1$ (`\eqref{PellCondition2}`). -/
theorem firstSelectionRule_two_three_iff_isGenPellSolution {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    firstSelectionRule 2 3 i j ↔
      Pell.IsGenPellSolution 3 (-2) (2 * (j : ℤ) - 1) (2 * (i : ℤ) - 1) := by
  rw [firstSelectionRule_two_three_iff_int hi hj, Pell.isGenPellSolution_iff]
  constructor <;> intro h
  · linear_combination 4 * h
  · have h4 : 4 * ((j : ℤ) ^ 2 - j - 3 * ((i : ℤ) ^ 2 - i)) = 0 := by linear_combination h
    omega

/-- The $n$-th Pell $x$-coordinate $x_n$ in $x_n + y_n\sqrt{3} = (1 + \sqrt{3})(2 + \sqrt{3})^n$
(eq. (62)). -/
@[expose] def pellSolX (n : ℕ) : ℤ :=
  Pell.genPellX 3 2 1 1 1 n

/-- The $n$-th Pell $y$-coordinate $y_n$ in $x_n + y_n\sqrt{3} = (1 + \sqrt{3})(2 + \sqrt{3})^n$
(eq. (62)). -/
@[expose] def pellSolY (n : ℕ) : ℤ :=
  Pell.genPellY 3 2 1 1 1 n

/-- Definitional unfolding of `pellSolX`. -/
theorem pellSolX_def (n : ℕ) : pellSolX n = Pell.genPellX 3 2 1 1 1 n := rfl

/-- Definitional unfolding of `pellSolY`. -/
theorem pellSolY_def (n : ℕ) : pellSolY n = Pell.genPellY 3 2 1 1 1 n := rfl

/-- Initial value $x_0 = 1$. -/
@[simp]
theorem pellSolX_zero : pellSolX 0 = 1 :=
  Pell.genPellX_zero 3 2 1 1 1

/-- Initial value $y_0 = 1$. -/
@[simp]
theorem pellSolY_zero : pellSolY 0 = 1 :=
  Pell.genPellY_zero 3 2 1 1 1

/-- Recurrence $x_{k+1} = 3y_k + 2x_k$ (eq. (63)). -/
theorem pellSolX_succ (k : ℕ) : pellSolX (k + 1) = 3 * pellSolY k + 2 * pellSolX k := by
  rw [pellSolX_def, Pell.genPellX_succ, ← pellSolX_def, ← pellSolY_def]
  ring

/-- Recurrence $y_{k+1} = 2y_k + x_k$ (eq. (63)). -/
theorem pellSolY_succ (k : ℕ) : pellSolY (k + 1) = 2 * pellSolY k + pellSolX k := by
  rw [pellSolY_def, Pell.genPellY_succ, ← pellSolX_def, ← pellSolY_def]
  ring

/-- Positivity $x_n \ge 1$ for all $n \in \mathbb{N}$. -/
theorem one_le_pellSolX (n : ℕ) : 1 ≤ pellSolX n :=
  Pell.one_le_genPellX (by decide) (by decide) (by decide) (by decide) (by decide) n

/-- Positivity $y_n \ge 1$ for all $n \in \mathbb{N}$. -/
theorem one_le_pellSolY (n : ℕ) : 1 ≤ pellSolY n :=
  Pell.one_le_genPellY (by decide) (by decide) (by decide) (by decide) (by decide) n

/-- Every $(x_n, y_n)$ solves $x_n^2 - 3y_n^2 = -2$. -/
theorem isGenPellSolution_pellSol (n : ℕ) :
    Pell.IsGenPellSolution 3 (-2) (pellSolX n) (pellSolY n) :=
  Pell.isGenPellSolution_genPell (by decide) (by rw [Pell.isGenPellSolution_iff]; decide) n

private lemma pellSol_odd (n : ℕ) : pellSolX n % 2 = 1 ∧ pellSolY n % 2 = 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    obtain ⟨hx, hy⟩ := ih
    rw [pellSolX_succ, pellSolY_succ]
    omega

/-- Every $x_n$ is odd. -/
theorem pellSolX_mod_two (n : ℕ) : pellSolX n % 2 = 1 :=
  (pellSol_odd n).1

/-- Every $y_n$ is odd. -/
theorem pellSolY_mod_two (n : ℕ) : pellSolY n % 2 = 1 :=
  (pellSol_odd n).2

/-- The $n$-th Pell Hamiltonian exponent $i_n = (y_n + 1)/2$. -/
@[expose] def pellExpI (n : ℕ) : ℕ :=
  (pellSolY n + 1).toNat / 2

/-- The $n$-th Pell Hamiltonian exponent $j_n = (x_n + 1)/2$. -/
@[expose] def pellExpJ (n : ℕ) : ℕ :=
  (pellSolX n + 1).toNat / 2

/-- Definitional unfolding of `pellExpI`. -/
theorem pellExpI_def (n : ℕ) : pellExpI n = (pellSolY n + 1).toNat / 2 := rfl

/-- Definitional unfolding of `pellExpJ`. -/
theorem pellExpJ_def (n : ℕ) : pellExpJ n = (pellSolX n + 1).toNat / 2 := rfl

/-- Positivity $1 \le i_n$ for all $n \in \mathbb{N}$. -/
theorem one_le_pellExpI (n : ℕ) : 1 ≤ pellExpI n := by
  have hy := one_le_pellSolY n
  rw [pellExpI_def]
  omega

/-- Positivity $1 \le j_n$ for all $n \in \mathbb{N}$. -/
theorem one_le_pellExpJ (n : ℕ) : 1 ≤ pellExpJ n := by
  have hx := one_le_pellSolX n
  rw [pellExpJ_def]
  omega

/-- Identity $2 i_n - 1 = y_n$ over $\mathbb{Z}$. -/
theorem two_mul_pellExpI_sub_one (n : ℕ) : 2 * (pellExpI n : ℤ) - 1 = pellSolY n := by
  have hy1 := one_le_pellSolY n
  have hy2 := pellSolY_mod_two n
  rw [pellExpI_def]
  omega

/-- Identity $2 j_n - 1 = x_n$ over $\mathbb{Z}$. -/
theorem two_mul_pellExpJ_sub_one (n : ℕ) : 2 * (pellExpJ n : ℤ) - 1 = pellSolX n := by
  have hx1 := one_le_pellSolX n
  have hx2 := pellSolX_mod_two n
  rw [pellExpJ_def]
  omega

/-- Every Pell exponent pair $(i_n, j_n)$ satisfies $j_n^2 - j_n = 3(i_n^2 - i_n)$. -/
theorem pellExp_quad_eq (n : ℕ) :
    (pellExpJ n : ℤ) ^ 2 - pellExpJ n = 3 * ((pellExpI n : ℤ) ^ 2 - pellExpI n) := by
  have hsol := isGenPellSolution_pellSol n
  rw [← two_mul_pellExpJ_sub_one n, ← two_mul_pellExpI_sub_one n,
    Pell.isGenPellSolution_iff] at hsol
  have h4 :
      4 * ((pellExpJ n : ℤ) ^ 2 - pellExpJ n - 3 * ((pellExpI n : ℤ) ^ 2 - pellExpI n)) = 0 := by
    linear_combination hsol
  omega

/-- Every Pell exponent pair $(i_n, j_n)$ satisfies `firstSelectionRule 2 3 i_n j_n`. -/
theorem firstSelectionRule_two_three_pellExp (n : ℕ) :
    firstSelectionRule 2 3 (pellExpI n) (pellExpJ n) :=
  (firstSelectionRule_two_three_iff_int (one_le_pellExpI n) (one_le_pellExpJ n)).mpr
    (pellExp_quad_eq n)

/-- Initial exponent $i_0 = 1$. -/
@[simp]
theorem pellExpI_zero : pellExpI 0 = 1 := by
  simp [pellExpI_def]

/-- Initial exponent $j_0 = 1$. -/
@[simp]
theorem pellExpJ_zero : pellExpJ 0 = 1 := by
  simp [pellExpJ_def]

/-- Recurrence $i_{k+1} = 2 i_k + j_k - 1$ (eq. (64)). -/
theorem pellExpI_succ (k : ℕ) : pellExpI (k + 1) = 2 * pellExpI k + pellExpJ k - 1 := by
  have hi := one_le_pellExpI k
  have hj := one_le_pellExpJ k
  have h1 := two_mul_pellExpI_sub_one (k + 1)
  have h2 := two_mul_pellExpI_sub_one k
  have h3 := two_mul_pellExpJ_sub_one k
  rw [pellSolY_succ] at h1
  omega

/-- Recurrence $j_{k+1} = 3 i_k + 2 j_k - 2$ (eq. (64)). -/
theorem pellExpJ_succ (k : ℕ) : pellExpJ (k + 1) = 3 * pellExpI k + 2 * pellExpJ k - 2 := by
  have hi := one_le_pellExpI k
  have hj := one_le_pellExpJ k
  have h1 := two_mul_pellExpJ_sub_one (k + 1)
  have h2 := two_mul_pellExpI_sub_one k
  have h3 := two_mul_pellExpJ_sub_one k
  rw [pellSolX_succ] at h1
  omega

private lemma pellExp_step_eval {k i j : ℕ} (hi : pellExpI k = i) (hj : pellExpJ k = j) :
    pellExpI (k + 1) = 2 * i + j - 1 ∧ pellExpJ (k + 1) = 3 * i + 2 * j - 2 := by
  rw [pellExpI_succ, pellExpJ_succ, hi, hj]
  exact ⟨rfl, rfl⟩

/-- Exact values of the first eight Pell exponent pairs $(i_n, j_n)$ for $n = 0, \dots, 7$
(Section 5.1, line 615). -/
theorem pellExp_first_eight :
    List.map (fun n ↦ (pellExpI n, pellExpJ n)) [0, 1, 2, 3, 4, 5, 6, 7] =
      [(1, 1), (2, 3), (6, 10), (21, 36), (77, 133), (286, 495), (1066, 1846), (3977, 6888)] := by
  obtain ⟨hi1, hj1⟩ := pellExp_step_eval pellExpI_zero pellExpJ_zero
  obtain ⟨hi2, hj2⟩ := pellExp_step_eval hi1 hj1
  obtain ⟨hi3, hj3⟩ := pellExp_step_eval hi2 hj2
  obtain ⟨hi4, hj4⟩ := pellExp_step_eval hi3 hj3
  obtain ⟨hi5, hj5⟩ := pellExp_step_eval hi4 hj4
  obtain ⟨hi6, hj6⟩ := pellExp_step_eval hi5 hj5
  obtain ⟨hi7, hj7⟩ := pellExp_step_eval hi6 hj6
  simp [hi1, hj1, hi2, hj2, hi3, hj3, hi4, hj4, hi5, hj5, hi6, hj6, hi7, hj7]

/-- Exact values of the first eight Pell coordinate pairs $(y_n, x_n)$ for $n = 0, \dots, 7$
(Section 5.1, line 617, with corrected $y_7 = 7953$). -/
theorem pellSol_first_eight :
    List.map (fun n ↦ (pellSolY n, pellSolX n)) [0, 1, 2, 3, 4, 5, 6, 7] =
      [(1, 1), (3, 5), (11, 19), (41, 71), (153, 265), (571, 989),
       (2131, 3691), (7953, 13775)] := by
  have h := pellExp_first_eight
  simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at h
  rcases h with ⟨⟨hi0, hj0⟩, ⟨hi1, hj1⟩, ⟨hi2, hj2⟩, ⟨hi3, hj3⟩,
    ⟨hi4, hj4⟩, ⟨hi5, hj5⟩, ⟨hi6, hj6⟩, ⟨hi7, hj7⟩⟩
  have hxy : ∀ n : ℕ, (pellSolY n, pellSolX n) =
      (2 * (pellExpI n : ℤ) - 1, 2 * (pellExpJ n : ℤ) - 1) :=
    fun n ↦ Prod.ext (two_mul_pellExpI_sub_one n).symm (two_mul_pellExpJ_sub_one n).symm
  simp only [List.map_cons, List.map_nil, hxy, hi0, hj0, hi1, hj1, hi2, hj2, hi3, hj3,
    hi4, hj4, hi5, hj5, hi6, hj6, hi7, hj7]
  norm_num

/-- Strict monotonicity of $n \mapsto i_n$. -/
theorem pellExpI_strictMono : StrictMono pellExpI := by
  intro a b hab
  have hmono : StrictMono pellSolY :=
    Pell.genPellY_strictMono (by decide) (by decide) (by decide) (by decide) (by decide)
  have hlt := hmono hab
  have ha := two_mul_pellExpI_sub_one a
  have hb := two_mul_pellExpI_sub_one b
  omega

/-- **Complete Diophantine classification** for $(r, s) = (2, 3)$: every positive integer pair
$(i, j)$ ($i \ge 1, j \ge 1$) satisfying `firstSelectionRule 2 3 i j` equals $(i_n, j_n)$ for a
unique $n \in \mathbb{N}$. -/
theorem exists_unique_pellExp_of_firstSelectionRule_two_three {i j : ℕ}
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hsel : firstSelectionRule 2 3 i j) :
    ∃! n : ℕ, i = pellExpI n ∧ j = pellExpJ n := by
  have hsol := (firstSelectionRule_two_three_iff_isGenPellSolution hi hj).mp hsel
  obtain ⟨x₀, y₀, n, hx₀, hy₀, hsol₀, hbound, hxeq, hyeq⟩ :=
    Pell.exists_minimal_genPell_of_pos_of_neg (d := 3) (u := 2) (v := 1) (C := -2)
      (by decide) (by decide) (by decide) (by decide)
      (by omega : 1 ≤ 2 * (j : ℤ) - 1) (by omega : 1 ≤ 2 * (i : ℤ) - 1) hsol (by decide)
  have hy₀_eq : y₀ = 1 := by
    have : y₀ ^ 2 < 4 := by nlinarith
    nlinarith
  have hx₀_eq : x₀ = 1 := by
    rw [Pell.isGenPellSolution_iff, hy₀_eq] at hsol₀
    nlinarith
  subst hx₀_eq hy₀_eq
  have hi_eq : i = pellExpI n := by
    have h1 : 2 * (pellExpI n : ℤ) - 1 = Pell.genPellY 3 2 1 1 1 n :=
      two_mul_pellExpI_sub_one n
    linarith
  have hj_eq : j = pellExpJ n := by
    have h1 : 2 * (pellExpJ n : ℤ) - 1 = Pell.genPellX 3 2 1 1 1 n :=
      two_mul_pellExpJ_sub_one n
    linarith
  refine ⟨n, ⟨hi_eq, hj_eq⟩, ?_⟩
  rintro m ⟨him, -⟩
  exact pellExpI_strictMono.injective (him.symm.trans hi_eq)

/-- Difference of two Pell conditions (eq. (66)):
$m(m - 1) - l(l - 1) = 3[n(n - 1) - k(k - 1)]$. -/
theorem pell_quad_diff_eq {n m k l : ℕ}
    (h1 : (m : ℤ) ^ 2 - m = 3 * ((n : ℤ) ^ 2 - n))
    (h2 : (l : ℤ) ^ 2 - l = 3 * ((k : ℤ) ^ 2 - k)) :
    (m : ℤ) * (m - 1) - l * (l - 1) = 3 * ((n : ℤ) * (n - 1) - k * (k - 1)) := by
  linear_combination h1 - h2

/-- Any two solutions $(n, m)$ and $(k, l)$ of $j^2 - j = 3(i^2 - i)$ satisfy the second
selection rule `\eqref{2ndASR}`. -/
theorem secondSelectionRule_of_pell_quad {n m k l : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (h1 : (m : ℤ) ^ 2 - m = 3 * ((n : ℤ) ^ 2 - n))
    (h2 : (l : ℤ) ^ 2 - l = 3 * ((k : ℤ) ^ 2 - k)) :
    secondSelectionRule n m k l := by
  rw [secondSelectionRule_iff_int (by omega) (by omega)]
  have h1' : (m : ℤ) * (m - 1) - 3 * ((n : ℤ) * (n - 1)) = 0 := by linear_combination h1
  have h2' : (l : ℤ) * (l - 1) - 3 * ((k : ℤ) * (k - 1)) = 0 := by linear_combination h2
  linear_combination
    ((n : ℤ) * k - k * (n + k - 1)) * h1' + ((n : ℤ) * (n + k - 1) - n * k) * h2'

/-- Every pair of Pell hierarchy charges $I_{i_a, j_a}$ and $I_{i_b, j_b}$ satisfies
`secondSelectionRule`. -/
theorem secondSelectionRule_pellExp (a b : ℕ) :
    secondSelectionRule (pellExpI a) (pellExpJ a) (pellExpI b) (pellExpJ b) :=
  secondSelectionRule_of_pell_quad
    (one_le_pellExpI a) (one_le_pellExpJ a) (one_le_pellExpI b) (one_le_pellExpJ b)
    (pellExp_quad_eq a) (pellExp_quad_eq b)

/-- Mutual involution $\{I_{i_a, j_a}, I_{i_b, j_b}\} = 0$ for all $a, b \in \mathbb{N}$ on
$L$-periodic fields. -/
theorem monomialPoissonBracket_pellExp_eq_zero {L : ℝ} (a b : ℕ) {φ π : ℝ → ℝ}
    (hπ : ContDiff ℝ 1 π) (hv : ContDiff ℝ 1 (dx φ))
    (hπ_per : Function.Periodic π L) (hv_per : Function.Periodic (dx φ) L) :
    functionalPoissonBracket L
      (monomialDensity (pellExpI a) (pellExpJ a))
      (monomialDensity (pellExpI b) (pellExpJ b)) φ π = 0 :=
  monomialPoissonBracket_eq_zero_of_secondSelectionRule
    (one_le_pellExpI a) (one_le_pellExpJ a) (one_le_pellExpI b) (one_le_pellExpJ b)
    (secondSelectionRule_pellExp a b) hπ hv hπ_per hv_per

/-- Conservation $\frac{d}{dt} I_{i_a, j_a} = 0$ along the $(2, 3)$ Pell Hamiltonian flow
for all $a \in \mathbb{N}$ on $L$-periodic fields. -/
theorem deriv_monomialCharge_pellExp_eq_zero {L : ℝ} (a : ℕ) {φ π : ℝ → ℝ → ℝ}
    (hφ : ContDiff ℝ 2 (Function.uncurry φ)) (hπ : ContDiff ℝ 2 (Function.uncurry π))
    (hφ_per : ∀ t : ℝ, Function.Periodic (fun x ↦ φ x t) L)
    (hπ_per : ∀ t : ℝ, Function.Periodic (fun x ↦ π x t) L)
    (heom : IsHamiltonianEvolution (monomialDensity 2 3) φ π) (t₀ : ℝ) :
    deriv (fun t ↦ monomialCharge L (pellExpI a) (pellExpJ a)
      (fun x ↦ φ x t) (fun x ↦ π x t)) t₀ = 0 :=
  deriv_monomialCharge_eq_zero_of_firstSelectionRule
    (one_le_pellExpI a) (one_le_pellExpJ a) (by omega) (by omega)
    (firstSelectionRule_two_three_pellExp a) hφ hπ hφ_per hπ_per heom t₀

/-- **Liouville integrability of the $(r, s) = (2, 3)$ Pell hierarchy**: the infinite sequence
of monomial charges $I_{i_a, j_a}$ ($a \in \mathbb{N}$) is Liouville integrable on $L$-periodic
$C^2$ solutions of $H = I_{2,3}$. -/
theorem isLiouvilleIntegrable_pellHierarchy {L : ℝ} {φ π : ℝ → ℝ → ℝ}
    (hφ : ContDiff ℝ 2 (Function.uncurry φ)) (hπ : ContDiff ℝ 2 (Function.uncurry π))
    (hφ_per : ∀ t : ℝ, Function.Periodic (fun x ↦ φ x t) L)
    (hπ_per : ∀ t : ℝ, Function.Periodic (fun x ↦ π x t) L)
    (heom : IsHamiltonianEvolution (monomialDensity 2 3) φ π) :
    IsLiouvilleIntegrable L (fun a ↦ monomialDensity (pellExpI a) (pellExpJ a)) φ π := by
  refine ⟨fun a t ↦ deriv_monomialCharge_pellExp_eq_zero a hφ hπ hφ_per hπ_per heom t, ?_⟩
  intro a b t
  have hu_cd := contDiff_slice_pi hπ t
  have hv_cd := contDiff_slice_dx2 hφ t
  have hv_per : Function.Periodic (fun x ↦ dx2 φ x t) L := by
    intro x
    change dx2 φ (x + L) t = dx2 φ x t
    rw [dx2_def, dx2_def]
    have hshift : (fun y ↦ φ y t) = fun y ↦ φ (y + L) t := funext fun y ↦ (hφ_per t y).symm
    conv_rhs => rw [hshift]
    have hd0 : HasDerivAt (fun y ↦ φ y t) (deriv (fun y ↦ φ y t) (x + L)) (x + L) :=
      ((contDiff_slice_pi hφ t).differentiable one_ne_zero (x + L)).hasDerivAt
    exact ((hd0.comp x ((hasDerivAt_id' x).add_const L)).congr_deriv (mul_one _)).deriv.symm
  exact monomialPoissonBracket_pellExp_eq_zero a b hu_cd hv_cd (hπ_per t) hv_per

end Papers.arxiv_2608_11179
