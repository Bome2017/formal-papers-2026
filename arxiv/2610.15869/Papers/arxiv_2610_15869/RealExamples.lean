module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakob Cimprič, "Semiprime and real
   submodules of arbitrary modules are intersections of prime and real prime submodules",
   arXiv:2610.15869v1, https://arxiv.org/abs/2610.15869v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.Projective
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Data.Real.Basic
public import Papers.arxiv_2610_15869.RealModules

import Mathlib.Data.ZMod.QuotientRing
import Mathlib.RingTheory.DedekindDomain.PID
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Section 4 Examples: Dauns vs. Real, Cyclic, Projective, and Infinite Real Decompositions

Formalizes Examples `\label{ex:JS}` (lines 295–301), `\label{ex:cyclic}` (lines 311–317), and
`\label{ex:realinf}` (lines 319–321) from Jakob Cimprič, *Semiprime and real submodules of
arbitrary modules are intersections of prime and real prime submodules* (`arXiv:2610.15869`).

## Source correspondence

- Helper (`isFormallyReal_mvPolynomial_fin`): multivariate polynomial rings over formally real
  rings are formally real.
- `\label{ex:JS}` (lines 295–301): over $R = \mathbb{R}[x, y]$ with $J = (x, y)$, the submodule
  $N = J \cdot (x, y) \le R \times R$ has all colon ideals $(N : m) \in \{0, J, R\}$ real (and
  satisfies Dauns' radical-colon condition `Submodule.IsSemiprime`), yet fails `IsColonSemiprime`
  and hence fails `IsRealSubmodule`.
- `\label{ex:cyclic}` (lines 311–317):
  - `(1)` $\mathbb{Z}/p\mathbb{Z}$ and $\mathbb{R}[x, y]/(x^2 + y^2 + 1)$ are prime (hence
    colon-semiprime) modules that are not real.
  - `(2)` Over a formally real ring $R$, every free module $\iota \to_0 R$, every submodule of a
    free module, and every projective $R$-module is real (in particular over
    $\mathbb{R}[x_0, \dots, x_{d-1}]$).
  - `(3)` Over a PID, realness reduces to realness of all annihilator ideals $(0 :_R \{q\})$;
    over $\mathbb{Z}$, the only real ideals are $\bot$ and $\top$, so an abelian group is real
    iff it is torsion-free.
- `\label{ex:realinf}` (lines 319–321): over $R = \mathbb{R}[x, y]$, the direct sum
  $M = \bigoplus_{a \in \mathbb{R}} R/(x - a)$ is real, not finitely generated, and has real
  prime decomposition $\bot = \bigcap_{a \in \mathbb{R}} K(0, (x - a))$ with
  $K(0, (x - a)) = (x - a) M$.
-/

public section

namespace Papers.arxiv_2610_15869

open Submodule
open scoped DirectSum

/-! ### 1. Multivariate polynomial formal reality and two-variable helper equivalence -/

section MultivariateFormallyReal

/-- For every $d \in \mathbb{N}$ and formally real commutative ring $R$, the multivariate
polynomial ring $R[x_0, \dots, x_{d-1}]$ is formally real. -/
theorem isFormallyReal_mvPolynomial_fin (d : ℕ) {R : Type*} [CommRing R] [IsFormallyReal R] :
    IsFormallyReal (MvPolynomial (Fin d) R) := by
  induction d with
  | zero =>
    exact (RingEquiv.isFormallyReal_iff
      (MvPolynomial.isEmptyAlgEquiv R (Fin 0)).toRingEquiv).mpr inferInstance
  | succ d ih =>
    let _ : IsFormallyReal (MvPolynomial (Fin d) R) := ih
    exact (RingEquiv.isFormallyReal_iff
      (MvPolynomial.finSuccEquiv R d).toRingEquiv).mpr Polynomial.instIsFormallyReal

/-- The two-variable polynomial ring $\mathbb{R}[x, y]$ is formally real. -/
theorem isFormallyReal_mvPolynomial_fin_real (d : ℕ) :
    IsFormallyReal (MvPolynomial (Fin d) ℝ) :=
  isFormallyReal_mvPolynomial_fin d

private noncomputable def mvPolyTwoEquiv :
    MvPolynomial (Fin 2) ℝ ≃ₐ[ℝ] Polynomial (Polynomial ℝ) :=
  (MvPolynomial.finSuccEquiv ℝ 1).trans
    (Polynomial.mapAlgEquiv (MvPolynomial.uniqueAlgEquiv ℝ (Fin 1)))

private lemma mvPolyTwoEquiv_X_zero :
    mvPolyTwoEquiv (MvPolynomial.X 0) = (Polynomial.X : Polynomial (Polynomial ℝ)) := by
  simp [mvPolyTwoEquiv, MvPolynomial.finSuccEquiv_X_zero]

private lemma mvPolyTwoEquiv_X_one :
    mvPolyTwoEquiv (MvPolynomial.X 1) =
      (Polynomial.C (Polynomial.X : Polynomial ℝ) : Polynomial (Polynomial ℝ)) := by
  have h0 : MvPolynomial.uniqueAlgEquiv ℝ (Fin 1) (MvPolynomial.X 0) = Polynomial.X := by
    rw [show (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ) =
      MvPolynomial.monomial (Finsupp.single 0 1) 1 from rfl, MvPolynomial.uniqueAlgEquiv_monomial]
    ext n; simp [Polynomial.coeff_X, Polynomial.coeff_monomial, Finsupp.single_apply, eq_comm]
  rw [mvPolyTwoEquiv, AlgEquiv.trans_apply, show (1 : Fin 2) = Fin.succ 0 from rfl,
    MvPolynomial.finSuccEquiv_X_succ]
  change Polynomial.map (MvPolynomial.uniqueAlgEquiv ℝ (Fin 1)).toRingHom
      (Polynomial.C (MvPolynomial.X 0)) = Polynomial.C Polynomial.X
  rw [Polynomial.map_C]; exact congrArg Polynomial.C h0

private lemma mvPolyTwoEquiv_C (c : ℝ) :
    mvPolyTwoEquiv (MvPolynomial.C c) =
      (Polynomial.C (Polynomial.C c) : Polynomial (Polynomial ℝ)) := by
  rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes,
    IsScalarTower.algebraMap_apply ℝ (Polynomial ℝ) (Polynomial (Polynomial ℝ))]; rfl

end MultivariateFormallyReal

/-! ### 2. Example `ex:JS`: Dauns' condition vs. colon-semiprimality over `ℝ[x, y]` -/

section ExampleJS

local notation "R₂" => MvPolynomial (Fin 2) ℝ

/-- The maximal ideal $J = (x, y) = (X_0, X_1)$ in $\mathbb{R}[x, y]$. -/
noncomputable def idealJS : Ideal R₂ := Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1}

/-- Definitional unfolding of `idealJS`. -/
theorem idealJS_def :
    idealJS = Ideal.span {MvPolynomial.X (0 : Fin 2), MvPolynomial.X 1} := by rfl

/-- Membership in `idealJS` is vanishing at $(0, 0)$. -/
theorem mem_idealJS_iff {g : R₂} : g ∈ idealJS ↔ MvPolynomial.eval 0 g = 0 := by
  rw [idealJS_def]
  refine ⟨fun hg ↦ Submodule.span_induction (fun _ hx ↦ by rcases hx with rfl | rfl <;> simp)
      (by simp) (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
      (fun _ _ _ ha ↦ by rw [smul_eq_mul, map_mul, ha, mul_zero]) hg, fun hg ↦ ?_⟩
  rw [g.as_sum]; refine Ideal.sum_mem _ fun m hm ↦ ?_
  have hm_ne : m ≠ 0 := by
    rintro rfl; rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq] at hg
    exact (MvPolynomial.mem_support_iff.mp hm) hg
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hm_ne
  have hmul : MvPolynomial.monomial m (g.coeff m) =
      MvPolynomial.monomial (m - Finsupp.single i 1) (g.coeff m) * MvPolynomial.X i := by
    rw [show (MvPolynomial.X i : R₂) = MvPolynomial.monomial (Finsupp.single i 1) 1 from rfl,
      MvPolynomial.monomial_mul_monomial, mul_one,
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi))]
  exact hmul ▸ Ideal.mul_mem_left _ _ (by fin_cases i <;> exact Ideal.subset_span (by simp))

private noncomputable def evalAtOriginJS : R₂ →ₐ[ℝ] ℝ := MvPolynomial.aeval (0 : Fin 2 → ℝ)

private lemma ker_evalAtOriginJS : RingHom.ker evalAtOriginJS = idealJS := by
  ext g; rw [RingHom.mem_ker, mem_idealJS_iff]; rfl

private lemma surjective_evalAtOriginJS : Function.Surjective evalAtOriginJS :=
  fun c ↦ ⟨MvPolynomial.C c, by simp [evalAtOriginJS]⟩

/-- The $\mathbb{R}$-algebra isomorphism $\mathbb{R}[x, y] / J \simeq_{\mathbb{R}} \mathbb{R}$. -/
noncomputable def quotIdealJSAlgEquiv : (R₂ ⧸ idealJS) ≃ₐ[ℝ] ℝ :=
  (Ideal.quotientEquivAlgOfEq ℝ ker_evalAtOriginJS.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective surjective_evalAtOriginJS)

/-- Evaluation formula for `quotIdealJSAlgEquiv`. -/
@[simp]
theorem quotIdealJSAlgEquiv_mk (g : R₂) :
    quotIdealJSAlgEquiv (Ideal.Quotient.mk idealJS g) = MvPolynomial.eval 0 g := by
  rw [quotIdealJSAlgEquiv, AlgEquiv.trans_apply, Ideal.quotientEquivAlgOfEq_mk,
    Ideal.quotientKerAlgEquivOfSurjective_mk]; rfl

/-- The ideal $J = (x, y)$ is maximal in $\mathbb{R}[x, y]$. -/
theorem isMaximal_idealJS : idealJS.IsMaximal :=
  ker_evalAtOriginJS ▸ RingHom.ker_isMaximal_of_surjective _ surjective_evalAtOriginJS

/-- The ideal $J = (x, y)$ is prime in $\mathbb{R}[x, y]$. -/
theorem isPrime_idealJS : idealJS.IsPrime := isMaximal_idealJS.isPrime

private lemma isSumSq_map {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) {s : R}
    (hs : IsSumSq s) : IsSumSq (f s) := by
  induction hs with
  | zero => rw [map_zero]; exact IsSumSq.zero
  | sq_add b _ ih => rw [map_add, map_mul]; exact IsSumSq.sq_add (f b) ih

private lemma isReal_of_quotient_ringEquiv_formallyReal {R S : Type*} [CommRing R] [CommRing S]
    [IsFormallyReal S] {I : Ideal R} (e : (R ⧸ I) ≃+* S) : I.IsReal := by
  let _ : IsFormallyReal (R ⧸ I) := (RingEquiv.isFormallyReal_iff e).mpr inferInstance
  intro a s hs has
  rw [← Ideal.Quotient.eq_zero_iff_mem] at has ⊢
  rw [map_add, sq, map_mul] at has
  have hmul0 := IsFormallyReal.eq_zero_of_add_right (.mul_self _)
    (isSumSq_map (Ideal.Quotient.mk I) hs) has
  rw [← sq] at hmul0; exact sq_eq_zero_iff.mp hmul0

/-- The ideal $J = (x, y)$ is a real ideal of $\mathbb{R}[x, y]$ since
$\mathbb{R}[x, y] / J \simeq_{\mathbb{R}} \mathbb{R}$. -/
theorem isReal_idealJS : idealJS.IsReal :=
  isReal_of_quotient_ringEquiv_formallyReal quotIdealJSAlgEquiv.toRingEquiv

/-- The vector $f = (x, y) \in \mathbb{R}[x, y] \times \mathbb{R}[x, y]$. -/
noncomputable def vecJS : R₂ × R₂ := (MvPolynomial.X 0, MvPolynomial.X 1)

/-- Definitional unfolding of `vecJS`. -/
theorem vecJS_def : vecJS = (MvPolynomial.X (0 : Fin 2), MvPolynomial.X 1) := by rfl

/-- The submodule $N = J f = \{r \cdot (x, y) \mid r \in J\} \le R \times R$ of Example `ex:JS`. -/
noncomputable def submoduleJS : Submodule R₂ (R₂ × R₂) :=
  Submodule.map (LinearMap.toSpanSingleton R₂ (R₂ × R₂) vecJS) (idealJS : Submodule R₂ R₂)

/-- Definitional unfolding of `submoduleJS`. -/
theorem submoduleJS_def :
    submoduleJS = Submodule.map (LinearMap.toSpanSingleton R₂ (R₂ × R₂) vecJS)
      (idealJS : Submodule R₂ R₂) := by rfl

/-- Membership characterization for `submoduleJS`. -/
@[simp]
theorem mem_submoduleJS_iff {m : R₂ × R₂} : m ∈ submoduleJS ↔ ∃ r ∈ idealJS, r • vecJS = m :=
  Submodule.mem_map

private lemma X_zero_dvd_of_mul_X_one_eq_mul_X_zero {u v : R₂}
    (h : u * MvPolynomial.X 1 = v * MvPolynomial.X 0) : MvPolynomial.X 0 ∣ u := by
  have he : mvPolyTwoEquiv u * Polynomial.C Polynomial.X = mvPolyTwoEquiv v * Polynomial.X := by
    simpa only [map_mul, mvPolyTwoEquiv_X_zero, mvPolyTwoEquiv_X_one] using
      congrArg mvPolyTwoEquiv h
  have hcoeff0 : (mvPolyTwoEquiv u).coeff 0 * Polynomial.X = 0 := by
    simpa only [Polynomial.coeff_mul_C, Polynomial.coeff_mul_X_zero] using
      congrArg (fun p : Polynomial (Polynomial ℝ) ↦ p.coeff 0) he
  have hu0 : (mvPolyTwoEquiv u).coeff 0 = 0 :=
    (mul_eq_zero.mp hcoeff0).resolve_right Polynomial.X_ne_zero
  obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.mpr hu0
  refine ⟨mvPolyTwoEquiv.symm q, mvPolyTwoEquiv.injective ?_⟩
  simpa only [map_mul, mvPolyTwoEquiv_X_zero, AlgEquiv.apply_symm_apply] using hq

private lemma exists_smul_vecJS_of_colon_ne_bot {m : R₂ × R₂} {r : R₂} (hr0 : r ≠ 0)
    (hr : r ∈ submoduleJS.colon {m}) : ∃ s : R₂, m = s • vecJS := by
  rw [mem_colon_singleton, mem_submoduleJS_iff] at hr
  obtain ⟨t, -, ht⟩ := hr
  have hfst : r * m.1 = t * MvPolynomial.X 0 := (congrArg Prod.fst ht).symm
  have hsnd : r * m.2 = t * MvPolynomial.X 1 := (congrArg Prod.snd ht).symm
  have hcross : r * (m.1 * MvPolynomial.X 1 - m.2 * MvPolynomial.X 0) = 0 := by
    linear_combination MvPolynomial.X 1 * hfst - MvPolynomial.X 0 * hsnd
  have hdet : m.1 * MvPolynomial.X 1 = m.2 * MvPolynomial.X 0 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hcross).resolve_left hr0)
  obtain ⟨s, hs⟩ := X_zero_dvd_of_mul_X_one_eq_mul_X_zero hdet
  have hmul : (s * MvPolynomial.X 1) * MvPolynomial.X 0 = m.2 * MvPolynomial.X 0 := by
    linear_combination MvPolynomial.X 1 * hs.symm + hdet
  have hs2 : m.2 = s * MvPolynomial.X 1 := (mul_right_cancel₀ (MvPolynomial.X_ne_zero 0) hmul).symm
  exact ⟨s, Prod.ext (by simpa [vecJS, smul_eq_mul, mul_comm] using hs)
    (by simpa [vecJS, smul_eq_mul] using hs2)⟩

private lemma colon_smul_vecJS_eq (s : R₂) :
    submoduleJS.colon {s • vecJS} = (idealJS : Submodule R₂ R₂).colon {s} := by
  ext r; rw [mem_colon_singleton, mem_colon_singleton, mem_submoduleJS_iff]
  refine ⟨fun ⟨t, ht, htm⟩ ↦ ?_, fun hrs ↦ ⟨r * s, hrs, by rw [mul_smul]⟩⟩
  have hfst : t * MvPolynomial.X 0 = (r * s) * MvPolynomial.X 0 := by
    simpa [vecJS, smul_eq_mul, mul_assoc] using congrArg Prod.fst htm
  simpa [smul_eq_mul, mul_right_cancel₀ (MvPolynomial.X_ne_zero 0) hfst] using ht

/-- In Example `ex:JS`, every colon ideal $(N :_R \{m\})$ is equal to $\bot$, $J$, or $\top$. -/
theorem forall_colon_singleton_exJS (m : R₂ × R₂) :
    submoduleJS.colon {m} = ⊥ ∨ submoduleJS.colon {m} = idealJS ∨ submoduleJS.colon {m} = ⊤ := by
  by_cases hbot : submoduleJS.colon {m} = ⊥
  · exact Or.inl hbot
  · right; obtain ⟨r, hr, hr0⟩ := (Submodule.ne_bot_iff _).mp hbot
    obtain ⟨s, rfl⟩ := exists_smul_vecJS_of_colon_ne_bot hr0 hr
    rw [colon_smul_vecJS_eq]
    by_cases hs : s ∈ idealJS
    · right; rw [eq_top_iff']; intro u; rw [mem_colon_singleton, smul_eq_mul]
      exact idealJS.mul_mem_left u hs
    · left; ext u; rw [mem_colon_singleton, smul_eq_mul]
      exact ⟨fun hus ↦ (isPrime_idealJS.mem_or_mem hus).resolve_right hs,
        fun hu ↦ idealJS.mul_mem_right s hu⟩

private lemma ideal_isReal_bot_of_isFormallyReal {R : Type*} [CommRing R] [IsFormallyReal R] :
    (⊥ : Ideal R).IsReal := by
  intro a s hs has
  rw [Ideal.mem_bot] at has ⊢
  rw [sq] at has
  have hmul0 := IsFormallyReal.eq_zero_of_add_right (.mul_self a) hs has
  rw [← sq] at hmul0
  exact sq_eq_zero_iff.mp hmul0

/-- In Example `ex:JS`, every colon ideal $(N :_R \{m\})$ is a real ideal of $\mathbb{R}[x, y]$. -/
theorem forall_isReal_colon_singleton_exJS (m : R₂ × R₂) :
    (submoduleJS.colon {m}).IsReal := by
  rcases forall_colon_singleton_exJS m with h | h | h <;> rw [h]
  · let _ : IsFormallyReal R₂ := isFormallyReal_mvPolynomial_fin 2
    exact ideal_isReal_bot_of_isFormallyReal
  · exact isReal_idealJS
  · exact fun _ _ _ _ ↦ Submodule.mem_top

/-- Both coordinates of every element of $N$ in Example `ex:JS` belong to $J^2$. -/
theorem mem_idealJS_sq_of_mem_submoduleJS {m : R₂ × R₂} (hm : m ∈ submoduleJS) :
    m.1 ∈ idealJS ^ 2 ∧ m.2 ∈ idealJS ^ 2 := by
  obtain ⟨r, hr, rfl⟩ := mem_submoduleJS_iff.mp hm
  have hx0 : MvPolynomial.X (0 : Fin 2) ∈ idealJS := idealJS_def ▸ Ideal.subset_span (by simp)
  have hx1 : MvPolynomial.X (1 : Fin 2) ∈ idealJS := idealJS_def ▸ Ideal.subset_span (by simp)
  rw [sq]; exact ⟨Ideal.mul_mem_mul hr hx0, Ideal.mul_mem_mul hr hx1⟩

/-- The variable $x = X_0$ does not lie in $J^2$. -/
theorem X_zero_notMem_idealJS_sq : MvPolynomial.X (0 : Fin 2) ∉ idealJS ^ 2 := by
  have hcoeff : ∀ g ∈ idealJS ^ 2, g.coeff (Finsupp.single 0 1) = 0 := by
    intro g hg; rw [sq] at hg
    refine Submodule.mul_induction_on hg (fun a ha b hb ↦ ?_) fun g₁ g₂ h₁ h₂ ↦ by
      have had := (MvPolynomial.coeffAddMonoidHom (Finsupp.single 0 1)).map_add g₁ g₂
      change (g₁ + g₂).coeff _ = g₁.coeff _ + g₂.coeff _ at had; rw [had, h₁, h₂, add_zero]
    rw [MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero fun uv huv ↦ ?_
    rw [Finset.mem_antidiagonal] at huv
    have ha0 : a.coeff 0 = 0 := by
      simpa [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq] using mem_idealJS_iff.mp ha
    have hb0 : b.coeff 0 = 0 := by
      simpa [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq] using mem_idealJS_iff.mp hb
    have hcase : uv.1 = 0 ∨ uv.2 = 0 := by
      have h0 : uv.1 0 + uv.2 0 = 1 := by simpa using congrArg (fun d : Fin 2 →₀ ℕ ↦ d 0) huv
      have h1 : uv.1 1 + uv.2 1 = 0 := by simpa using congrArg (fun d : Fin 2 →₀ ℕ ↦ d 1) huv
      rcases Nat.eq_zero_or_pos (uv.1 0) with h0a | h0a
      · left; ext i; fin_cases i <;> simp [h0a, show uv.1 1 = 0 by omega]
      · right; ext i; fin_cases i <;> simp [show uv.2 0 = 0 by omega, show uv.2 1 = 0 by omega]
    rcases hcase with h1 | h2
    · rw [h1, ha0, zero_mul]
    · rw [h2, hb0, mul_zero]
  intro hx0
  exact one_ne_zero ((MvPolynomial.coeff_X_same (0 : Fin 2)).symm.trans (hcoeff _ hx0))

/-- In Example `ex:JS`, $f = (x, y) \notin N$. -/
theorem vecJS_notMem_submoduleJS : vecJS ∉ submoduleJS := fun hf ↦
  X_zero_notMem_idealJS_sq (mem_idealJS_sq_of_mem_submoduleJS hf).1

/-- In Example `ex:JS`, $N$ is a proper submodule of $\mathbb{R}[x, y]^2$. -/
theorem submoduleJS_ne_top : submoduleJS ≠ ⊤ := fun htop ↦
  vecJS_notMem_submoduleJS (htop.symm ▸ mem_top)

/-- In Example `ex:JS`, $N$ satisfies Dauns' condition `Submodule.IsSemiprime`
($N \neq \top$ and $r^2 \cdot m \in N \implies r \cdot m \in N$), because every colon ideal
$(N :_R \{m\})$ is real and hence radical. -/
theorem isSemiprime_exJS : submoduleJS.IsSemiprime :=
  ⟨submoduleJS_ne_top, forall_isRadical_colon_singleton_iff.mp fun m ↦
    (forall_isReal_colon_singleton_exJS m).isRadical⟩

/-- In Example `ex:JS`, $(N :_R \{f\}) = J$. -/
theorem colon_vecJS_exJS : submoduleJS.colon {vecJS} = idealJS := by
  rw [← one_smul R₂ vecJS, colon_smul_vecJS_eq]; ext r; simp [mem_colon_singleton, smul_eq_mul]

/-- In Example `ex:JS`, $f \in (N :_R \{f\}) \cdot \top$. -/
theorem vecJS_mem_colon_smul_top_exJS :
    vecJS ∈ (submoduleJS.colon {vecJS}) • (⊤ : Submodule R₂ (R₂ × R₂)) := by
  rw [colon_vecJS_exJS]
  have hx0 : MvPolynomial.X (0 : Fin 2) ∈ idealJS := idealJS_def ▸ Ideal.subset_span (by simp)
  have hx1 : MvPolynomial.X (1 : Fin 2) ∈ idealJS := idealJS_def ▸ Ideal.subset_span (by simp)
  have hdecomp : vecJS = (MvPolynomial.X (0 : Fin 2) : R₂) • ((1 : R₂), (0 : R₂)) +
      (MvPolynomial.X (1 : Fin 2) : R₂) • ((0 : R₂), (1 : R₂)) :=
    Prod.ext (by simp [vecJS]) (by simp [vecJS])
  exact hdecomp ▸ Submodule.add_mem _ (smul_mem_smul hx0 mem_top) (smul_mem_smul hx1 mem_top)

/-- In Example `ex:JS`, $N$ is not colon-semiprime. -/
theorem not_isColonSemiprime_exJS : ¬ IsColonSemiprime submoduleJS := fun h ↦
  vecJS_notMem_submoduleJS (h.mem_of_mem_colon_singleton_smul_top vecJS_mem_colon_smul_top_exJS)

/-- In Example `ex:JS`, $N$ is not a real submodule. -/
theorem not_isRealSubmodule_exJS : ¬ IsRealSubmodule submoduleJS := fun h ↦
  not_isColonSemiprime_exJS h.isColonSemiprime

end ExampleJS

/-! ### 3. Example `ex:cyclic`: cyclic, projective, and PID real modules -/

section ExampleCyclic

/-- A cyclic quotient module $R / I$ is real if and only if the ideal $I$ is real. -/
theorem isRealModule_quotient_ideal_iff {R : Type*} [CommRing R] (I : Ideal R) :
    IsRealModule R (R ⧸ I) ↔ I.IsReal :=
  (isRealSubmodule_iff (N := (I : Submodule R R))).symm.trans isRealSubmodule_ideal_iff

/-- For every prime $p \in \mathbb{N}$, the principal ideal $(p) \le \mathbb{Z}$ is a prime
$\mathbb{Z}$-submodule. -/
theorem isPrime_span_prime_int {p : ℕ} (hp : Nat.Prime p) :
    Submodule.IsPrime (Ideal.span {(p : ℤ)} : Submodule ℤ ℤ) :=
  Submodule.isPrime_iff_idealIsPrime.mpr
    ((Ideal.span_singleton_prime (Nat.cast_ne_zero.mpr hp.ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp hp))

/-- For every prime $p \in \mathbb{N}$, $(p) \le \mathbb{Z}$ is not a real ideal, since
$1^2 + \dots + 1^2 = p \in (p)$. -/
theorem not_isReal_span_prime_int {p : ℕ} (hp : Nat.Prime p) :
    ¬ (Ideal.span {(p : ℤ)}).IsReal := by
  intro hreal
  have hmem : (1 : ℤ) ^ 2 + ((p - 1 : ℕ) : ℤ) ∈ Ideal.span {(p : ℤ)} := by
    have hsum : (1 : ℤ) ^ 2 + ((p - 1 : ℕ) : ℤ) = (p : ℤ) := by have := hp.one_le; omega
    rw [hsum]; exact Ideal.subset_span (Set.mem_singleton _)
  obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp (hreal (IsSumSq.natCast (p - 1)) hmem)
  exact hp.ne_one (Int.ofNat.inj (Int.eq_one_of_dvd_one (Int.natCast_nonneg p) ⟨k, hk⟩))

/-- For every prime $p \in \mathbb{N}$, $(p) \le \mathbb{Z}$ is not a real submodule. -/
theorem not_isRealSubmodule_span_prime_int {p : ℕ} (hp : Nat.Prime p) :
    ¬ IsRealSubmodule (Ideal.span {(p : ℤ)} : Submodule ℤ ℤ) := by
  rw [isRealSubmodule_ideal_iff]; exact not_isReal_span_prime_int hp

private lemma isPrimeModule_congr {R M M' : Type*} [CommRing R] [AddCommGroup M]
    [AddCommGroup M'] [Module R M] [Module R M'] (e : M ≃ₗ[R] M') :
    IsPrimeModule R M ↔ IsPrimeModule R M' := by
  rw [← isPrime_bot_iff, ← isPrime_bot_iff, ← isPrime_comap_equiv_iff e]
  have hker : (⊥ : Submodule R M').comap e.toLinearMap = ⊥ := by ext x; simp
  rw [hker]

/-- For every prime $p \in \mathbb{N}$, the cyclic abelian group $\mathbb{Z}/p\mathbb{Z}$ is a
prime $\mathbb{Z}$-module, yet not a real $\mathbb{Z}$-module. -/
theorem isPrimeModule_and_not_isRealModule_zmod {p : ℕ} (hp : Nat.Prime p) :
    IsPrimeModule ℤ (ZMod p) ∧ ¬ IsRealModule ℤ (ZMod p) := by
  let e : (ℤ ⧸ Ideal.span {(p : ℤ)}) ≃ₗ[ℤ] ZMod p :=
    (Int.quotientSpanNatEquivZMod p).toAddEquiv.toIntLinearEquiv
  refine ⟨(isPrimeModule_congr e).mp (isPrime_iff_quotient.mp (isPrime_span_prime_int hp)), ?_⟩
  intro hreal; rw [← isRealModule_congr e] at hreal
  exact not_isRealSubmodule_span_prime_int hp (isRealSubmodule_iff.mpr hreal)

/-- For every prime $p \in \mathbb{N}$, $\mathbb{Z}/p\mathbb{Z}$ is colon-semiprime over
$\mathbb{Z}$, witnessing that real modules form a proper subclass of colon-semiprime modules. -/
theorem isColonSemiprimeModule_zmod_prime {p : ℕ} (hp : Nat.Prime p) :
    IsColonSemiprimeModule ℤ (ZMod p) :=
  (isPrimeModule_and_not_isRealModule_zmod hp).1.isColonSemiprimeModule

local notation "R₂" => MvPolynomial (Fin 2) ℝ

/-- The principal ideal $I = (x^2 + y^2 + 1)$ of $\mathbb{R}[x, y]$. -/
noncomputable def idealSumSqAddOne : Ideal R₂ :=
  Ideal.span {MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 + 1}

/-- Definitional unfolding of `idealSumSqAddOne`. -/
theorem idealSumSqAddOne_def :
    idealSumSqAddOne = Ideal.span {MvPolynomial.X (0 : Fin 2) ^ 2 + MvPolynomial.X 1 ^ 2 + 1} := by
  rfl

private lemma mvPolyTwoEquiv_sumSqAddOne :
    mvPolyTwoEquiv (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 + 1) =
      (Polynomial.X ^ 2 + Polynomial.C (Polynomial.X ^ 2 + 1) : Polynomial (Polynomial ℝ)) := by
  simp only [map_add, map_pow, map_one, mvPolyTwoEquiv_X_zero, mvPolyTwoEquiv_X_one, add_assoc]

/-- In $\mathbb{R}[y][x]$, the polynomial $x^2 + (y^2 + 1)$ is irreducible. -/
theorem irreducible_X_sq_add_C_X_sq_add_one :
    Irreducible (Polynomial.X ^ 2 + Polynomial.C (Polynomial.X ^ 2 + 1) :
      Polynomial (Polynomial ℝ)) := by
  set P : Polynomial (Polynomial ℝ) := Polynomial.X ^ 2 + Polynomial.C (Polynomial.X ^ 2 + 1)
  have hmonic : P.Monic := Polynomial.monic_X_pow_add_C _ (by decide)
  have hdeg : P.natDegree = 2 := by
    rw [show P = Polynomial.X ^ 2 + Polynomial.C (Polynomial.X ^ 2 + 1) from rfl]; compute_degree!
  refine ⟨fun hunit ↦ by have := Polynomial.natDegree_eq_zero_of_isUnit hunit; omega,
    fun A B hAB ↦ ?_⟩
  have hA0 : A ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hAB; exact hmonic.ne_zero hAB
  have hB0 : B ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hAB; exact hmonic.ne_zero hAB
  have hdeg_add : A.natDegree + B.natDegree = 2 := by
    rw [← hdeg, hAB, Polynomial.natDegree_mul hA0 hB0]
  have hlead : A.leadingCoeff * B.leadingCoeff = 1 := by
    rw [← Polynomial.leadingCoeff_mul, ← hAB, hmonic.leadingCoeff]
  by_cases hA_deg : A.natDegree = 0
  · left; rw [Polynomial.eq_C_of_natDegree_eq_zero hA_deg]
    rw [Polynomial.leadingCoeff, hA_deg] at hlead
    exact (IsUnit.of_mul_eq_one B.leadingCoeff hlead).map Polynomial.C
  · by_cases hB_deg : B.natDegree = 0
    · right; rw [Polynomial.eq_C_of_natDegree_eq_zero hB_deg]
      rw [mul_comm, Polynomial.leadingCoeff, hB_deg] at hlead
      exact (IsUnit.of_mul_eq_one A.leadingCoeff hlead).map Polynomial.C
    · exfalso
      have hA1 : A.natDegree = 1 := by omega
      let a₁ : Polynomial ℝ := A.leadingCoeff; let u : Polynomial ℝ := B.leadingCoeff
      let g : Polynomial ℝ := -(u * A.coeff 0)
      have hA_eq : A = Polynomial.C a₁ * Polynomial.X + Polynomial.C (A.coeff 0) := by
        simpa only [a₁, Polynomial.leadingCoeff, hA1] using
          Polynomial.eq_X_add_C_of_natDegree_le_one hA1.le
      have hAg : A.eval g = 0 := by
        rw [hA_eq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, Polynomial.eval_C]
        linear_combination -A.coeff 0 * hlead
      have hPg : P.eval g = 0 := by rw [hAB, Polynomial.eval_mul, hAg, zero_mul]
      have hsum0 : (1 : Polynomial ℝ) + (g ^ 2 + Polynomial.X ^ 2) = 0 := by
        have hp : g ^ 2 + (Polynomial.X ^ 2 + 1) = 0 := by simpa [P] using hPg
        linear_combination hp
      have hsq : IsSumSq (g ^ 2 + Polynomial.X ^ 2) :=
        (IsSquare.sq g).isSumSq.add (IsSquare.sq Polynomial.X).isSumSq
      have _ : IsFormallyReal (Polynomial ℝ) := Polynomial.instIsFormallyReal
      have _ : IsSemireal (Polynomial ℝ) := IsFormallyReal.toIsSemireal
      exact IsSemireal.one_add_ne_zero hsq hsum0

/-- The ideal $I = (x^2 + y^2 + 1)$ is prime in $\mathbb{R}[x, y]$. -/
theorem isPrime_idealSumSqAddOne : idealSumSqAddOne.IsPrime := by
  have hprime_P : Prime (Polynomial.X ^ 2 + Polynomial.C (Polynomial.X ^ 2 + 1) :
      Polynomial (Polynomial ℝ)) :=
    UniqueFactorizationMonoid.irreducible_iff_prime.mp irreducible_X_sq_add_C_X_sq_add_one
  have hprime_R : Prime (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 + 1 : R₂) := by
    rw [← mvPolyTwoEquiv_sumSqAddOne] at hprime_P
    exact (MulEquiv.prime_iff mvPolyTwoEquiv.toMulEquiv).mp hprime_P
  rw [idealSumSqAddOne_def]
  exact (Ideal.span_singleton_prime hprime_R.ne_zero).mpr hprime_R

/-- Viewed as an $\mathbb{R}[x, y]$-submodule of $\mathbb{R}[x, y]$, $(x^2 + y^2 + 1)$ is prime.
-/
theorem isPrime_submodule_idealSumSqAddOne :
    Submodule.IsPrime (idealSumSqAddOne : Submodule R₂ R₂) :=
  Submodule.isPrime_iff_idealIsPrime.mpr isPrime_idealSumSqAddOne

/-- The ideal $I = (x^2 + y^2 + 1)$ of $\mathbb{R}[x, y]$ is not real, as
$1^2 + x^2 + y^2 \in I$ while $1 \notin I$. -/
theorem not_isReal_idealSumSqAddOne : ¬ idealSumSqAddOne.IsReal := by
  intro hreal
  have hmem : (1 : R₂) ^ 2 + (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2) ∈ idealSumSqAddOne := by
    rw [show (1 : R₂) ^ 2 + (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2) =
      MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 + 1 by ring, idealSumSqAddOne_def]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hsq : IsSumSq (MvPolynomial.X (0 : Fin 2) ^ 2 + MvPolynomial.X 1 ^ 2 : R₂) :=
    (IsSquare.sq (MvPolynomial.X 0)).isSumSq.add (IsSquare.sq (MvPolynomial.X 1)).isSumSq
  exact isPrime_idealSumSqAddOne.ne_top (Ideal.eq_top_of_isUnit_mem _ (hreal hsq hmem) isUnit_one)

/-- As an $\mathbb{R}[x, y]$-submodule of $\mathbb{R}[x, y]$, $(x^2 + y^2 + 1)$ is not real. -/
theorem not_isRealSubmodule_idealSumSqAddOne :
    ¬ IsRealSubmodule (idealSumSqAddOne : Submodule R₂ R₂) := by
  rw [isRealSubmodule_ideal_iff]; exact not_isReal_idealSumSqAddOne

/-- The quotient $\mathbb{R}[x, y] / (x^2 + y^2 + 1)$ is a prime $\mathbb{R}[x, y]$-module, yet
not a real $\mathbb{R}[x, y]$-module. -/
theorem isPrimeModule_and_not_isRealModule_quot_idealSumSqAddOne :
    IsPrimeModule R₂ (R₂ ⧸ idealSumSqAddOne) ∧ ¬ IsRealModule R₂ (R₂ ⧸ idealSumSqAddOne) :=
  ⟨isPrime_iff_quotient.mp isPrime_submodule_idealSumSqAddOne,
    fun h ↦ not_isRealSubmodule_idealSumSqAddOne (isRealSubmodule_iff.mpr h)⟩

/-- Any formally real commutative ring $R$ is a real $R$-module over itself. -/
theorem isRealModule_self_of_isFormallyReal {R : Type*} [CommRing R] [IsFormallyReal R] :
    IsRealModule R R :=
  isRealSubmodule_bot_iff.mp
    (isRealSubmodule_ideal_iff.mpr ideal_isReal_bot_of_isFormallyReal)

/-- Every free module $\iota \to_0 R$ over a formally real commutative ring $R$ is real. -/
theorem isRealModule_finsupp_of_isFormallyReal {R : Type*} (ι : Type*) [CommRing R]
    [IsFormallyReal R] : IsRealModule R (ι →₀ R) :=
  (isRealModule_self_of_isFormallyReal (R := R)).finsupp

/-- Every submodule of a free module $\iota \to_0 R$ over a formally real commutative ring $R$ is
real. -/
theorem isRealModule_submodule_finsupp_of_isFormallyReal {R ι : Type*} [CommRing R]
    [IsFormallyReal R] (L : Submodule R (ι →₀ R)) : IsRealModule R L :=
  (isRealModule_finsupp_of_isFormallyReal ι).submodule L

/-- Every projective module over a formally real commutative ring $R$ is real. -/
theorem isRealModule_of_projective {R P : Type*} [CommRing R] [IsFormallyReal R] [AddCommGroup P]
    [Module R P] [Module.Projective R P] : IsRealModule R P := by
  obtain ⟨s, hs⟩ := Module.projective_def'.mp ‹Module.Projective R P›
  have hs_inj : Function.Injective s :=
    Function.LeftInverse.injective (g := Finsupp.linearCombination R id) fun x ↦ by
      simpa using LinearMap.congr_fun hs x
  exact (isRealModule_finsupp_of_isFormallyReal P).of_injective hs_inj

/-- Every projective module over $\mathbb{R}[x_0, \dots, x_{d-1}]$ is real. -/
theorem isRealModule_of_projective_mvPolynomial_fin (d : ℕ) {P : Type*} [AddCommGroup P]
    [Module (MvPolynomial (Fin d) ℝ) P] [Module.Projective (MvPolynomial (Fin d) ℝ) P] :
    IsRealModule (MvPolynomial (Fin d) ℝ) P :=
  let _ : IsFormallyReal (MvPolynomial (Fin d) ℝ) := isFormallyReal_mvPolynomial_fin d
  isRealModule_of_projective

/-- Over a principal ideal domain $R$, an $R$-module $M$ is real if and only if $(0 :_R \{q\})$
is a real ideal for every $q \in M$. -/
theorem isRealModule_iff_forall_isReal_of_isPrincipalIdealRing {R M : Type*} [CommRing R]
    [IsDomain R] [IsPrincipalIdealRing R] [AddCommGroup M] [Module R M] :
    IsRealModule R M ↔ ∀ q : M, ((⊥ : Submodule R M).colon {q}).IsReal :=
  isRealModule_iff_forall_isReal_of_isDedekindDomain

/-- Over $\mathbb{Z}$, the only real ideals are $\bot$ and $\top$. -/
theorem ideal_isReal_int_iff (I : Ideal ℤ) : I.IsReal ↔ I = ⊥ ∨ I = ⊤ := by
  refine ⟨fun hreal ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨n, rfl⟩ := Submodule.IsPrincipal.principal I
    change Ideal.IsReal (Ideal.span {n}) at hreal; change Ideal.span {n} = ⊥ ∨ Ideal.span {n} = ⊤
    rw [Ideal.span_singleton_eq_span_singleton.mpr (Int.associated_natAbs n)] at hreal ⊢
    rcases Nat.eq_zero_or_pos n.natAbs with hn0 | hn_pos
    · left; rw [hn0, Nat.cast_zero, Set.singleton_zero, Ideal.span_zero]
    · right
      have hmem : (1 : ℤ) ^ 2 + ((n.natAbs - 1 : ℕ) : ℤ) ∈
          Ideal.span ({(n.natAbs : ℤ)} : Set ℤ) := by
        rw [show (1 : ℤ) ^ 2 + ((n.natAbs - 1 : ℕ) : ℤ) = (n.natAbs : ℤ) by omega]
        exact Ideal.subset_span (Set.mem_singleton _)
      exact Ideal.eq_top_of_isUnit_mem _ (hreal (IsSumSq.natCast (n.natAbs - 1)) hmem) isUnit_one
  · rcases h with rfl | rfl
    · exact Ideal.isReal_bot_int
    · exact fun _ _ _ _ ↦ Submodule.mem_top

/-- An abelian group is a real $\mathbb{Z}$-module if and only if it is torsion-free. -/
theorem isRealModule_int_iff_isTorsionFree (M : Type*) [AddCommGroup M] :
    IsRealModule ℤ M ↔ Module.IsTorsionFree ℤ M := by
  rw [isRealModule_iff_forall_isReal_of_isPrincipalIdealRing, Module.isTorsionFree_iff_smul_eq_zero]
  refine ⟨fun h r q hrq ↦ ?_, fun h q ↦ ?_⟩
  · rcases (ideal_isReal_int_iff _).mp (h q) with hbot | htop
    · left
      have hr : r ∈ (⊥ : Submodule ℤ M).colon {q} := mem_colon_singleton.mpr ((mem_bot ℤ).mpr hrq)
      rwa [hbot, mem_bot] at hr
    · right; have h1 : (1 : ℤ) ∈ (⊥ : Submodule ℤ M).colon {q} := htop ▸ mem_top
      rwa [mem_colon_singleton, mem_bot, one_smul] at h1
  · rw [ideal_isReal_int_iff]
    by_cases hq : q = 0
    · right; rw [eq_top_iff']; intro r; rw [mem_colon_singleton, mem_bot, hq, smul_zero]
    · left; rw [eq_bot_iff]; intro r hr; rw [mem_colon_singleton, mem_bot] at hr
      exact (mem_bot ℤ).mpr ((h r q hr).resolve_right hq)

end ExampleCyclic

/-! ### 4. Example `ex:realinf`: infinite real-prime decomposition of `⨁ a : ℝ, R / (x - a)` -/

section ExampleRealInf

local notation "R₂" => MvPolynomial (Fin 2) ℝ

/-- The principal ideal $(x - a) = (X_0 - C a)$ of $\mathbb{R}[x, y]$ for $a \in \mathbb{R}$. -/
noncomputable def pa (a : ℝ) : Ideal R₂ := Ideal.span {MvPolynomial.X 0 - MvPolynomial.C a}

/-- Definitional unfolding of `pa`. -/
theorem pa_def (a : ℝ) :
    pa a = Ideal.span {MvPolynomial.X (0 : Fin 2) - MvPolynomial.C a} := by rfl

/-- Membership characterization for `pa a`. -/
theorem mem_pa_iff (a : ℝ) {f : R₂} :
    f ∈ pa a ↔ MvPolynomial.X (0 : Fin 2) - MvPolynomial.C a ∣ f := by
  rw [pa_def, Ideal.mem_span_singleton]

private noncomputable def evalAtConstY (a : ℝ) : R₂ →ₐ[ℝ] Polynomial ℝ :=
  MvPolynomial.aeval ![Polynomial.C a, Polynomial.X]

private lemma evalAtConstY_eq_eval_mvPolyTwoEquiv (a : ℝ) (f : R₂) :
    evalAtConstY a f = (mvPolyTwoEquiv f).eval (Polynomial.C a) := by
  have h : (evalAtConstY a).toRingHom =
      (Polynomial.evalRingHom (Polynomial.C a)).comp mvPolyTwoEquiv.toRingHom := by
    refine MvPolynomial.ringHom_ext (fun c ↦ ?_) (fun i ↦ ?_)
    · simp [evalAtConstY, mvPolyTwoEquiv_C]
    · fin_cases i <;> simp [evalAtConstY, mvPolyTwoEquiv_X_zero, mvPolyTwoEquiv_X_one]
  exact RingHom.congr_fun h f

private lemma ker_evalAtConstY (a : ℝ) : RingHom.ker (evalAtConstY a) = pa a := by
  ext f
  rw [RingHom.mem_ker, evalAtConstY_eq_eval_mvPolyTwoEquiv, mem_pa_iff,
    ← Polynomial.IsRoot.def, ← Polynomial.dvd_iff_isRoot]
  refine ⟨fun ⟨q, hq⟩ ↦ ⟨mvPolyTwoEquiv.symm q, mvPolyTwoEquiv.injective ?_⟩,
    fun ⟨q, hq⟩ ↦ ⟨mvPolyTwoEquiv q, by
      simpa only [map_mul, map_sub, mvPolyTwoEquiv_X_zero, mvPolyTwoEquiv_C] using
        congrArg mvPolyTwoEquiv hq⟩⟩
  simpa only [map_mul, map_sub, mvPolyTwoEquiv_X_zero, mvPolyTwoEquiv_C,
    AlgEquiv.apply_symm_apply] using hq

private lemma surjective_evalAtConstY (a : ℝ) : Function.Surjective (evalAtConstY a) := fun p ↦ by
  have h : (evalAtConstY a).comp (Polynomial.aeval (MvPolynomial.X 1)) =
      AlgHom.id ℝ (Polynomial ℝ) := Polynomial.algHom_ext (by simp [evalAtConstY])
  exact ⟨Polynomial.aeval (MvPolynomial.X 1) p, AlgHom.congr_fun h p⟩

/-- The $\mathbb{R}$-algebra isomorphism
$\mathbb{R}[x, y] / (x - a) \simeq_{\mathbb{R}} \mathbb{R}[y]$. -/
noncomputable def quotPaAlgEquiv (a : ℝ) : (R₂ ⧸ pa a) ≃ₐ[ℝ] Polynomial ℝ :=
  (Ideal.quotientEquivAlgOfEq ℝ (ker_evalAtConstY a).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (surjective_evalAtConstY a))

/-- Evaluation formula for `quotPaAlgEquiv`. -/
@[simp]
theorem quotPaAlgEquiv_mk (a : ℝ) (f : R₂) :
    quotPaAlgEquiv a (Ideal.Quotient.mk (pa a) f) =
      MvPolynomial.aeval ![Polynomial.C a, Polynomial.X] f := by
  rw [quotPaAlgEquiv, AlgEquiv.trans_apply, Ideal.quotientEquivAlgOfEq_mk,
    Ideal.quotientKerAlgEquivOfSurjective_mk]; rfl

/-- For every $a \in \mathbb{R}$, the ideal $(x - a)$ is prime in $\mathbb{R}[x, y]$. -/
theorem pa_isPrime (a : ℝ) : (pa a).IsPrime :=
  ker_evalAtConstY a ▸ RingHom.ker_isPrime _

/-- For every $a \in \mathbb{R}$, the ideal $(x - a)$ is real in $\mathbb{R}[x, y]$ since
$\mathbb{R}[x, y] / (x - a) \simeq_{\mathbb{R}} \mathbb{R}[y]$. -/
theorem pa_isReal (a : ℝ) : (pa a).IsReal :=
  let _ : IsFormallyReal (Polynomial ℝ) := Polynomial.instIsFormallyReal
  isReal_of_quotient_ringEquiv_formallyReal (quotPaAlgEquiv a).toRingEquiv

local instance instIsPrimePa (a : ℝ) : (pa a).IsPrime := pa_isPrime a

/-- In Example `ex:realinf`, $M = \bigoplus_{a \in \mathbb{R}} R / (x - a)$ is a real
$\mathbb{R}[x, y]$-module. -/
theorem isRealModule_exRealInf : IsRealModule R₂ (⨁ a : ℝ, (R₂ ⧸ pa a)) :=
  IsRealModule.directSum fun a ↦ (isRealModule_quotient_ideal_iff (pa a)).mpr (pa_isReal a)

/-- In Example `ex:realinf`, $M = \bigoplus_{a \in \mathbb{R}} R / (x - a)$ is not finitely
generated over $\mathbb{R}[x, y]$. -/
theorem not_finite_exRealInf : ¬ Module.Finite R₂ (⨁ a : ℝ, (R₂ ⧸ pa a)) := by
  intro hfin; obtain ⟨s, hs⟩ := hfin.fg_top; classical
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset (s.biUnion DFinsupp.support)
  have hzero : ∀ q ∈ Submodule.span R₂ (s : Set (⨁ b : ℝ, (R₂ ⧸ pa b))), q a = 0 := fun q hq ↦
    Submodule.span_induction (fun g hg ↦ by_contra fun hga ↦
        ha (Finset.mem_biUnion.mpr ⟨g, hg, DFinsupp.mem_support_iff.mpr hga⟩))
      rfl (fun _ _ _ _ h₁ h₂ ↦ by simp [h₁, h₂]) (fun r _ _ h ↦ by simp [DirectSum.smul_apply, h])
      hq
  have h1 := hzero (DirectSum.of (fun b : ℝ ↦ R₂ ⧸ pa b) a 1) (hs.symm ▸ mem_top)
  rw [DirectSum.of_eq_same] at h1
  have _ : Nontrivial (R₂ ⧸ pa a) := Ideal.Quotient.nontrivial_iff.mpr (pa_isPrime a).ne_top
  exact one_ne_zero h1

/-- In Example `ex:realinf`, $(x - a) M = \bigoplus_{b \neq a} R / (x - b)$, i.e., $q \in (x - a) M$
if and only if $q_a = 0$. -/
theorem smul_top_exRealInf (a : ℝ) (q : ⨁ b : ℝ, (R₂ ⧸ pa b)) :
    q ∈ pa a • (⊤ : Submodule R₂ (⨁ b : ℝ, (R₂ ⧸ pa b))) ↔ q a = 0 := by
  classical
  refine ⟨fun hq ↦ ?_, fun hqa ↦ ?_⟩
  · refine smul_induction_on hq (fun r hr y _ ↦ ?_) (fun z₁ z₂ h₁ h₂ ↦ by simp [h₁, h₂])
    change (r • y) a = 0; rw [DirectSum.smul_apply]
    have hr0 : Ideal.Quotient.mk (pa a) r = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hr
    change Ideal.Quotient.mk (pa a) r * y a = 0; rw [hr0, zero_mul]
  · rw [← DirectSum.sum_support_of q]
    refine Submodule.sum_mem _ fun b hb ↦ ?_
    have hba : b ≠ a := by rintro rfl; exact (DFinsupp.mem_support_iff.mp hb) hqa
    let c : R₂ := MvPolynomial.C (b - a)⁻¹
    let w : ⨁ d : ℝ, (R₂ ⧸ pa d) := DirectSum.of (fun d : ℝ ↦ R₂ ⧸ pa d) b (c • q b)
    have hsmul : (MvPolynomial.X (0 : Fin 2) - MvPolynomial.C a : R₂) • w =
        DirectSum.of (fun d : ℝ ↦ R₂ ⧸ pa d) b (q b) := by
      rw [← DirectSum.of_smul]; congr 1
      have hdecomp : (MvPolynomial.X (0 : Fin 2) - MvPolynomial.C a : R₂) * c =
          1 + (MvPolynomial.X 0 - MvPolynomial.C b) * c := by
        have h1 : (MvPolynomial.C (b - a) : R₂) * c = 1 := by
          dsimp [c]; rw [← map_mul, mul_inv_cancel₀ (sub_ne_zero.mpr hba), map_one]
        rw [← h1, map_sub]; ring
      rw [← mul_smul, hdecomp, add_smul, one_smul]
      have hkill : ((MvPolynomial.X (0 : Fin 2) - MvPolynomial.C b : R₂) * c) • q b = 0 := by
        change Ideal.Quotient.mk (pa b) ((MvPolynomial.X 0 - MvPolynomial.C b) * c) * q b = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr
          (Ideal.mul_mem_right c _ ((mem_pa_iff b).mpr dvd_rfl)), zero_mul]
      rw [hkill, add_zero]
    rw [← hsmul]; exact smul_mem_smul ((mem_pa_iff a).mpr dvd_rfl) mem_top

/-- In Example `ex:realinf`, $K(0, (x - a)) = (x - a) M$. -/
theorem primeComponent_exRealInf (a : ℝ) :
    primeComponent (⊥ : Submodule R₂ (⨁ b : ℝ, (R₂ ⧸ pa b))) (pa a) =
      pa a • (⊤ : Submodule R₂ (⨁ b : ℝ, (R₂ ⧸ pa b))) := by
  refine le_antisymm (fun q hq ↦ ?_) (smul_top_le_primeComponent _ _)
  obtain ⟨s, hs, hsq⟩ := mem_primeComponent_iff.mp hq
  rw [bot_sup_eq, smul_top_exRealInf] at hsq; rw [smul_top_exRealInf]
  have hs0 : Ideal.Quotient.mk (pa a) s ≠ 0 := mt Ideal.Quotient.eq_zero_iff_mem.mp hs
  have hmul : Ideal.Quotient.mk (pa a) s * q a = 0 := by
    rw [← Ideal.Quotient.algebraMap_eq, ← Algebra.smul_def, ← DirectSum.smul_apply]; exact hsq
  have _ : IsDomain (R₂ ⧸ pa a) := Ideal.Quotient.isDomain (pa a)
  exact (mul_eq_zero.mp hmul).resolve_left hs0

/-- Each $K(0, (x - a))$ is a real prime submodule of $M = \bigoplus_{b \in \mathbb{R}} R/(x - b)$
with $(K(0, (x - a)) :_R M) = (x - a)$. -/
theorem isRealPrimeSubmodule_primeComponent_exRealInf (a : ℝ) :
    IsRealPrimeSubmodule
        (primeComponent (⊥ : Submodule R₂ (⨁ b : ℝ, (R₂ ⧸ pa b))) (pa a)) ∧
      (primeComponent (⊥ : Submodule R₂ (⨁ b : ℝ, (R₂ ⧸ pa b))) (pa a)).colon Set.univ = pa a := by
  let P := primeComponent (⊥ : Submodule R₂ (⨁ b : ℝ, (R₂ ⧸ pa b))) (pa a)
  have hne : P ≠ ⊤ := fun htop ↦ by
    have hmem : DirectSum.of (fun b : ℝ ↦ R₂ ⧸ pa b) a 1 ∈ P := htop.symm ▸ mem_top
    dsimp only [P] at hmem
    rw [primeComponent_exRealInf, smul_top_exRealInf, DirectSum.of_eq_same] at hmem
    have _ : Nontrivial (R₂ ⧸ pa a) := Ideal.Quotient.nontrivial_iff.mpr (pa_isPrime a).ne_top
    exact one_ne_zero hmem
  exact ⟨isRealPrimeSubmodule_primeComponent_of_ne_top (pa_isReal a) hne,
    colon_univ_primeComponent_of_ne_top hne⟩

/-- In Example `ex:realinf`, $0 = \bigcap_{a \in \mathbb{R}} K(0, (x - a))$ is a decomposition of
the zero submodule into real prime submodules. -/
theorem decomposition_exRealInf :
    (⊥ : Submodule R₂ (⨁ b : ℝ, (R₂ ⧸ pa b))) =
      ⨅ a : ℝ, primeComponent (⊥ : Submodule R₂ (⨁ b : ℝ, (R₂ ⧸ pa b))) (pa a) := by
  ext q; simp only [mem_bot, mem_iInf, primeComponent_exRealInf, smul_top_exRealInf]
  exact ⟨fun h _ ↦ h ▸ DirectSum.zero_apply _, fun h ↦ DFinsupp.ext h⟩

end ExampleRealInf

end Papers.arxiv_2610_15869
