module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jay Jorgenson, Anders Karlsson, Lejla
   Smajlović, "Resultants, Recursive Formulas and Binet Formulas for $\textrm{SU}(N)$ Verlinde
   Sums", arXiv:2609.36088, https://arxiv.org/abs/2609.36088. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Papers.arxiv_2609_36088.Defs

import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The Resultant Construction for $\mathrm{SU}(N)$ Verlinde Sums

This module formalizes the resultant construction of the characteristic polynomial $D_N(w)$ for
$\mathrm{SU}(N)$ Verlinde sums from Jorgenson, Karlsson, and Smajlović (`arXiv:2609.36088`, `v1`),
verified under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2609.36088».resultant_eq_zero_iff_exists_common_root`,
  `Papers.«arxiv-2609.36088».resultant_monic_eq_prod_roots`,
  `Papers.«arxiv-2609.36088».resultant_mul_left_of_ne_zero`: classical resultant properties
  over an integral domain inside an algebraically closed field.
* `Papers.«arxiv-2609.36088».iteratedResultant`, `Papers.«arxiv-2609.36088».multisetPiFin`,
  `Papers.«arxiv-2609.36088».map_iteratedResultant_eq_prod_multisetPi`,
  `Papers.«arxiv-2609.36088».map_iteratedResultant_eq_prod_roots`,
  `Papers.«arxiv-2609.36088».natDegree_iteratedResultant_eq_of_coeff_ne_zero`,
  `Papers.«arxiv-2609.36088».widetildeD`:
  iterated resultant elimination, multiset root-product formulas, and $\widetilde{D}_N(w)$.
* `Papers.«arxiv-2609.36088».vandermondeProd_sq_unitCircle`,
  `Papers.«arxiv-2609.36088».master_nondegenerate`, `Papers.«arxiv-2609.36088».master_degenerate`,
  `Papers.«arxiv-2609.36088».card_muMTuples_injective`,
  `Papers.«arxiv-2609.36088».birthday_ratio_eq_prod`: unit-circle sign identity, non-degenerate
  and degenerate dichotomy on $\mu_m^{N-1}$, tuple counts, and the birthday proportion formula.
* `Papers.«arxiv-2609.36088».widetildeD_eq`, `Papers.«arxiv-2609.36088».verlindePoly_pow_extract`:
  the resultant decomposition $\widetilde{D}_N(w) = \varepsilon_{N, m} w^{m^{N-1} - M_N(m)(N-1)!}
  D_N(w)^{(N-1)!}$ and root-extraction identity for $N \ge 3$.

## Source correspondence

* `JKS_SUN_26Sep_AK.tex`, Section 2.1 (`lem:resultant-basics`, `rem:iterated`, `eq:bigresultant`),
  Section 3.1 (`lem:sign`, `eq:sign_formula`, `lem:master`, `cor:count`, `rem:counts`,
  `rem:rel_size`), and Section 3.2 (`thm:resultant`, `eq:resultant_decomposition`,
  `cor:extract`), `arXiv:2609.36088`.
-/

public section

namespace Papers.arxiv_2609_36088

open Complex Polynomial

/-! ### Elimination definitions -/

section EliminationDefs

/-- The cyclotomic-defining polynomial $Q(u) = u^m - 1$. -/
noncomputable def unitPolyQ (m : ℕ) (R : Type*) [CommRing R] : R[X] := X ^ m - 1

theorem unitPolyQ_def (m : ℕ) (R : Type*) [CommRing R] : unitPolyQ m R = X ^ m - 1 := by rfl

/-- The auxiliary polynomial
$W_N(u_1, \dots, u_{N-1}; w) = w \prod_{a=1}^{N-1} u_a^{N-1} - (-1)^{\binom{N}{2}}
\Delta(1, u_1, \dots, u_{N-1})^2$ with coefficients in `R[X]`. -/
noncomputable def auxPolyW (N : ℕ) (R : Type*) [CommRing R] :
    MvPolynomial (Fin (N - 1)) R[X] :=
  MvPolynomial.C Polynomial.X * (∏ i : Fin (N - 1), MvPolynomial.X i ^ (N - 1)) -
    (-1 : MvPolynomial (Fin (N - 1)) R[X]) ^ N.choose 2 * vandermondeProd (oneConsFin
      fun i : Fin (N - 1) ↦ (MvPolynomial.X i : MvPolynomial (Fin (N - 1)) R[X])) ^ 2

theorem auxPolyW_def (N : ℕ) (R : Type*) [CommRing R] :
    auxPolyW N R = MvPolynomial.C Polynomial.X * (∏ i : Fin (N - 1), MvPolynomial.X i ^ (N - 1)) -
      (-1 : MvPolynomial (Fin (N - 1)) R[X]) ^ N.choose 2 * vandermondeProd (oneConsFin
        fun i : Fin (N - 1) ↦ (MvPolynomial.X i : MvPolynomial (Fin (N - 1)) R[X])) ^ 2 := by rfl

/-- Evaluation of $W_N$ at tuple $u \in R^{N-1}$ and parameter $w \in R$. -/
def evalAuxPolyW {N : ℕ} {R : Type*} [CommRing R] (u : Fin (N - 1) → R) (w : R) : R :=
  w * (∏ i : Fin (N - 1), u i ^ (N - 1)) -
    (-1 : R) ^ N.choose 2 * vandermondeProd (oneConsFin u) ^ 2

theorem evalAuxPolyW_def {N : ℕ} {R : Type*} [CommRing R] (u : Fin (N - 1) → R) (w : R) :
    evalAuxPolyW u w = w * (∏ i : Fin (N - 1), u i ^ (N - 1)) -
      (-1 : R) ^ N.choose 2 * vandermondeProd (oneConsFin u) ^ 2 := by rfl

private lemma oneConsFin_map_apply {N : ℕ} {R S : Type*} [One R] [One S] (φ : R → S)
    (h1 : φ 1 = 1) (f : Fin (N - 1) → R) :
    (fun a : Fin N ↦ φ (oneConsFin f a)) = oneConsFin fun i ↦ φ (f i) := by
  funext a; have hN : 1 ≤ N := Nat.lt_of_le_of_lt (Nat.zero_le _) a.2
  by_cases ha : a.1 = 0
  · rw [show a = ⟨0, hN⟩ from Fin.ext ha, oneConsFin_zero hN, oneConsFin_zero hN, h1]
  · let i : Fin (N - 1) := ⟨a.1 - 1, by omega⟩
    rw [show a = ⟨i.1 + 1, by omega⟩ from Fin.ext (by simp [i]; omega),
      oneConsFin_succ hN, oneConsFin_succ hN]

@[simp] theorem evalAuxPolyW_eq_eval {N : ℕ} {R : Type*} [CommRing R]
    (u : Fin (N - 1) → R) (w : R) :
    (MvPolynomial.eval (fun i ↦ Polynomial.C (u i)) (auxPolyW N R)).eval w =
      evalAuxPolyW u w := by
  let ev : MvPolynomial (Fin (N - 1)) R[X] →+* R :=
    (Polynomial.evalRingHom w).comp (MvPolynomial.eval₂Hom (RingHom.id R[X]) fun i ↦ C (u i))
  change ev (auxPolyW N R) = evalAuxPolyW u w
  have hv : ev (vandermondeProd (oneConsFin fun i : Fin (N - 1) ↦
      (MvPolynomial.X i : MvPolynomial (Fin (N - 1)) R[X]))) =
      vandermondeProd (oneConsFin u) := by
    rw [map_vandermondeProd ev, oneConsFin_map_apply ev (map_one ev)]; simp [ev]
  rw [auxPolyW_def, map_sub, map_mul, map_mul, map_pow, map_pow, map_neg, map_one, hv,
    evalAuxPolyW_def]; simp [ev]

/-- Splitting off the last coordinate `Fin.last j` of `MvPolynomial (Fin (j + 1)) S` as a
univariate polynomial over `MvPolynomial (Fin j) S`. -/
noncomputable def finLastPolyEquiv (S : Type*) [CommSemiring S] (j : ℕ) :
    MvPolynomial (Fin (j + 1)) S ≃ₐ[S] Polynomial (MvPolynomial (Fin j) S) :=
  (MvPolynomial.renameEquiv S finSuccEquivLast).trans (MvPolynomial.optionEquivLeft S (Fin j))

@[simp] theorem finLastPolyEquiv_X_last (S : Type*) [CommSemiring S] (j : ℕ) :
    finLastPolyEquiv S j (MvPolynomial.X (Fin.last j)) = Polynomial.X := by
  simp [finLastPolyEquiv]

@[simp] theorem finLastPolyEquiv_X_castSucc (S : Type*) [CommSemiring S] (j : ℕ) (i : Fin j) :
    finLastPolyEquiv S j (MvPolynomial.X i.castSucc) = Polynomial.C (MvPolynomial.X i) := by
  simp [finLastPolyEquiv]

@[simp] theorem finLastPolyEquiv_C (S : Type*) [CommSemiring S] (j : ℕ) (s : S) :
    finLastPolyEquiv S j (MvPolynomial.C s) = Polynomial.C (MvPolynomial.C s) := by
  simp [finLastPolyEquiv]

/-- Iterated resultant eliminating `u_{k-1}, \dots, u_0` from innermost to outermost. -/
noncomputable def iteratedResultant {k : ℕ} {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (f : Fin k → R[X]) (g : MvPolynomial (Fin k) S) : S :=
  match k with
  | 0 => MvPolynomial.eval Fin.elim0 g
  | j + 1 => iteratedResultant (fun i : Fin j ↦ f i.castSucc) (Polynomial.resultant
      ((f (Fin.last j)).map (algebraMap R (MvPolynomial (Fin j) S))) (finLastPolyEquiv S j g))

@[simp] theorem iteratedResultant_zero {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (f : Fin 0 → R[X]) (g : MvPolynomial (Fin 0) S) :
    iteratedResultant f g = MvPolynomial.eval Fin.elim0 g := by rfl

@[simp] theorem iteratedResultant_succ {j : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (f : Fin (j + 1) → R[X]) (g : MvPolynomial (Fin (j + 1)) S) :
    iteratedResultant f g = iteratedResultant (fun i : Fin j ↦ f i.castSucc) (Polynomial.resultant
      ((f (Fin.last j)).map (algebraMap R (MvPolynomial (Fin j) S))) (finLastPolyEquiv S j g)) :=
  by rfl

/-- The iterated resultant polynomial $\widetilde{D}_N(w)$ eliminating $u_1, \dots, u_{N-1}$
against $Q(u) = u^m - 1$. -/
noncomputable def widetildeD (m N : ℕ) (R : Type*) [CommRing R] : R[X] :=
  iteratedResultant (fun _ : Fin (N - 1) ↦ unitPolyQ m R) (auxPolyW N R)

theorem widetildeD_def (m N : ℕ) (R : Type*) [CommRing R] :
    widetildeD m N R =
      iteratedResultant (fun _ : Fin (N - 1) ↦ unitPolyQ m R) (auxPolyW N R) := by rfl

/-- Sign factor $\varepsilon_{N, m}$ in the resultant decomposition: $(-1)^{m-1}$ for $N = 2$ and
$1$ for $N \ne 2$. -/
def resultantSign (N m : ℕ) : ℤ := if N = 2 then (-1 : ℤ) ^ (m - 1) else 1

theorem resultantSign_def (N m : ℕ) :
    resultantSign N m = if N = 2 then (-1 : ℤ) ^ (m - 1) else 1 := by rfl

@[simp] theorem resultantSign_two (m : ℕ) : resultantSign 2 m = (-1 : ℤ) ^ (m - 1) := by
  simp [resultantSign]

@[simp] theorem resultantSign_of_three_le {N : ℕ} (hN : 3 ≤ N) (m : ℕ) :
    resultantSign N m = 1 := by
  have hne : N ≠ 2 := by omega
  simp [resultantSign, hne]

end EliminationDefs

/-! ### Section 2.1: Resultant basics and iterated resultant product formula -/

section ResultantBasics

/-- For nonzero polynomials $f, g \in R[X]$ over an integral domain embedded in an algebraically
closed field $K$, $\mathrm{Res}(f, g) = 0$ iff $f$ and $g$ share a root in $K$. -/
theorem resultant_eq_zero_iff_exists_common_root {R K : Type*} [CommRing R]
    [Field K] [IsAlgClosed K] [Algebra R K] [FaithfulSMul R K] {f g : R[X]}
    (hf : f ≠ 0) (hg : g ≠ 0) :
    Polynomial.resultant f g = 0 ↔
      ∃ α : K, Polynomial.aeval α f = 0 ∧ Polynomial.aeval α g = 0 := by
  let φ := algebraMap R K; have hφ := FaithfulSMul.algebraMap_injective R K
  have hfK : f.map φ ≠ 0 := (Polynomial.map_ne_zero_iff hφ).mpr hf
  have hgK : g.map φ ≠ 0 := (Polynomial.map_ne_zero_iff hφ).mpr hg
  have hres : φ (Polynomial.resultant f g) = Polynomial.resultant (f.map φ) (g.map φ) := by
    change φ (Polynomial.resultant f g f.natDegree g.natDegree) =
      Polynomial.resultant (f.map φ) (g.map φ) (f.map φ).natDegree (g.map φ).natDegree
    rw [Polynomial.natDegree_map_eq_of_injective hφ f,
      Polynomial.natDegree_map_eq_of_injective hφ g, Polynomial.resultant_map_map]
  have hiff :=
    (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := K) K (f.map φ) (g.map φ)).not
  push Not at hiff; rw [← hφ.eq_iff, map_zero, hres, Polynomial.resultant_eq_zero_iff]
  exact ⟨fun ⟨_, h⟩ ↦ let ⟨α, h1, h2⟩ := hiff.mp h
    ⟨α, by simpa [Polynomial.aeval_def, Polynomial.eval₂_map] using h1,
      by simpa [Polynomial.aeval_def, Polynomial.eval₂_map] using h2⟩,
    fun ⟨α, h1, h2⟩ ↦ ⟨Or.inl hfK, hiff.mpr ⟨α,
      by simpa [Polynomial.aeval_def, Polynomial.eval₂_map] using h1,
      by simpa [Polynomial.aeval_def, Polynomial.eval₂_map, hgK] using h2⟩⟩⟩

/-- For monic $f \in R[X]$ and any $g \in R[X]$, $\mathrm{Res}(f, g)$ evaluates in an
algebraically closed field $K$ to $\prod_{\alpha} g(\alpha)$ over the multiset of roots of $f$
in $K$. -/
theorem resultant_monic_eq_prod_roots {R K : Type*} [CommRing R]
    [Field K] [IsAlgClosed K] [Algebra R K] [FaithfulSMul R K] {f : R[X]}
    (hf : f.Monic) (g : R[X]) :
    algebraMap R K (Polynomial.resultant f g) =
      (((f.map (algebraMap R K)).roots).map fun α : K ↦ Polynomial.aeval α g).prod := by
  let φ := algebraMap R K
  have heq := Polynomial.resultant_eq_prod_eval (f.map φ) (g.map φ) g.natDegree
    Polynomial.natDegree_map_le (IsAlgClosed.splits (f.map φ))
  rw [(hf.map φ).leadingCoeff, one_pow, one_mul] at heq
  change φ (Polynomial.resultant f g f.natDegree g.natDegree) = _
  rw [← Polynomial.resultant_map_map f g f.natDegree g.natDegree φ,
    ← Polynomial.natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective R K) f, heq]
  exact congrArg Multiset.prod
    (Multiset.map_congr rfl fun α _ ↦ Polynomial.eval_map_algebraMap g α)

/-- Multiplicativity of `Polynomial.resultant` in the left factor for nonzero polynomials over an
integral domain. -/
theorem resultant_mul_left_of_ne_zero {R : Type*} [CommRing R] [IsDomain R]
    {f₁ f₂ g : R[X]} (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0) :
    Polynomial.resultant (f₁ * f₂) g =
      Polynomial.resultant f₁ g * Polynomial.resultant f₂ g := by
  rw [Polynomial.resultant, Polynomial.natDegree_mul hf₁ hf₂]
  exact Polynomial.resultant_mul_left f₁ f₂ g g.natDegree le_rfl

private lemma finLastPolyEquiv_map {S T : Type*} [CommRing S] [CommRing T] (φ : S →+* T) (j : ℕ)
    (g : MvPolynomial (Fin (j + 1)) S) :
    finLastPolyEquiv T j (MvPolynomial.map φ g) =
      (finLastPolyEquiv S j g).map (MvPolynomial.map φ) := by
  have hLR : (finLastPolyEquiv T j).toRingHom.comp (MvPolynomial.map φ) =
      (Polynomial.mapRingHom (MvPolynomial.map φ)).comp (finLastPolyEquiv S j).toRingHom :=
    MvPolynomial.ringHom_ext (fun _ ↦ by simp [finLastPolyEquiv]) fun i ↦ by
      induction i using Fin.lastCases <;> simp [finLastPolyEquiv]
  exact congrArg (fun h ↦ h g) hLR

private lemma resultant_map_monic {R S : Type*} [CommRing R] [CommRing S] [Nontrivial S]
    (φ : R →+* S) {p : R[X]} (hp : p.Monic) (q : R[X]) :
    φ (Polynomial.resultant p q) = Polynomial.resultant (p.map φ) (q.map φ) := by
  have hdeg := hp.natDegree_map φ
  have hadd := Polynomial.resultant_add_right_deg (p.map φ) (q.map φ) (p.map φ).natDegree
    (q.map φ).natDegree (q.natDegree - (q.map φ).natDegree) le_rfl
  rw [Nat.add_sub_cancel' Polynomial.natDegree_map_le, (hp.map φ).coeff_natDegree,
    one_pow, one_mul, hdeg] at hadd
  change φ (Polynomial.resultant p q p.natDegree q.natDegree) =
    Polynomial.resultant (p.map φ) (q.map φ) (p.map φ).natDegree (q.map φ).natDegree
  rw [hdeg, ← hadd, Polynomial.resultant_map_map]

/-- Mapping an `iteratedResultant` along compatible ring homs when each $f_i$ is monic. -/
theorem map_iteratedResultant {k : ℕ} {R₁ S₁ R₂ S₂ : Type*} [CommRing R₁] [CommRing S₁]
    [Algebra R₁ S₁] [CommRing R₂] [CommRing S₂] [Algebra R₂ S₂]
    (ψ : R₁ →+* R₂) (φ : S₁ →+* S₂)
    (hcomm : ∀ r : R₁, φ (algebraMap R₁ S₁ r) = algebraMap R₂ S₂ (ψ r))
    (f : Fin k → R₁[X]) (hf : ∀ i, (f i).Monic) (g : MvPolynomial (Fin k) S₁) :
    φ (iteratedResultant f g) =
      iteratedResultant (fun i ↦ (f i).map ψ) (MvPolynomial.map φ g) := by
  induction k with
  | zero =>
    rw [iteratedResultant_zero, iteratedResultant_zero, MvPolynomial.map_eval]
    exact congrArg (fun u ↦ MvPolynomial.eval u _) (funext fun i ↦ Fin.elim0 i)
  | succ j ih =>
    have hcomm_mv : (MvPolynomial.map φ).comp (algebraMap R₁ (MvPolynomial (Fin j) S₁)) =
        (algebraMap R₂ (MvPolynomial (Fin j) S₂)).comp ψ := RingHom.ext fun r ↦ by
      change MvPolynomial.map φ (MvPolynomial.C (algebraMap R₁ S₁ r)) =
        MvPolynomial.C (algebraMap R₂ S₂ (ψ r))
      rw [MvPolynomial.map_C, hcomm r]
    have hmapf : ((f (Fin.last j)).map ψ).map (algebraMap R₂ (MvPolynomial (Fin j) S₂)) =
        ((f (Fin.last j)).map (algebraMap R₁ (MvPolynomial (Fin j) S₁))).map
          (MvPolynomial.map φ) := by rw [Polynomial.map_map, Polynomial.map_map, hcomm_mv]
    rw [iteratedResultant_succ, ih (fun i ↦ f i.castSucc) (fun i ↦ hf i.castSucc),
      iteratedResultant_succ, finLastPolyEquiv_map, hmapf]
    congr 1; nontriviality S₂
    exact resultant_map_monic (MvPolynomial.map φ) ((hf (Fin.last j)).map _) _

/-- Cartesian product of a `Fin k`-indexed family of multisets, preserving root multiplicities. -/
def multisetPiFin : {k : ℕ} → {B : Type*} → (Fin k → Multiset B) → Multiset (Fin k → B)
  | 0, _, _ => {Fin.elim0}
  | j + 1, _, s => (multisetPiFin (fun i : Fin j ↦ s i.castSucc)).bind fun u ↦
      (s (Fin.last j)).map fun α ↦ Fin.snoc u α

theorem multisetPiFin_zero {B : Type*} (s : Fin 0 → Multiset B) :
    multisetPiFin s = {Fin.elim0} := by rfl

theorem multisetPiFin_succ {j : ℕ} {B : Type*} (s : Fin (j + 1) → Multiset B) :
    multisetPiFin s = (multisetPiFin (fun i : Fin j ↦ s i.castSucc)).bind fun u ↦
      (s (Fin.last j)).map fun α ↦ Fin.snoc u α := by rfl

theorem mem_multisetPiFin {k : ℕ} {B : Type*} {s : Fin k → Multiset B} {u : Fin k → B} :
    u ∈ multisetPiFin s ↔ ∀ i : Fin k, u i ∈ s i := by
  induction k with
  | zero =>
    simp only [multisetPiFin_zero, Multiset.mem_singleton]
    exact ⟨fun h i ↦ Fin.elim0 i, fun _ ↦ Subsingleton.elim u Fin.elim0⟩
  | succ j ih =>
    rw [multisetPiFin_succ, Multiset.mem_bind]
    constructor
    · rintro ⟨v, hv, hmem⟩
      obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.mp hmem
      intro i; induction i using Fin.lastCases with
      | last => simpa using hα
      | cast i => simpa using (ih.mp hv) i
    · intro hu
      refine ⟨fun i ↦ u i.castSucc, ih.mpr fun i ↦ hu i.castSucc,
        Multiset.mem_map.mpr ⟨u (Fin.last j), hu (Fin.last j), ?_⟩⟩
      ext i; induction i using Fin.lastCases <;> simp

theorem card_multisetPiFin {k : ℕ} {B : Type*} (s : Fin k → Multiset B) :
    (multisetPiFin s).card = ∏ i : Fin k, (s i).card := by
  induction k with
  | zero => simp [multisetPiFin_zero]
  | succ j ih =>
    rw [multisetPiFin_succ, Multiset.card_bind, Fin.prod_univ_castSucc]
    have hcomp : (fun u : Fin j → B ↦
        ((s (Fin.last j)).map fun α ↦ Fin.snoc (α := fun _ ↦ B) u α).card) =
        fun _ ↦ (s (Fin.last j)).card :=
      funext fun _ ↦ Multiset.card_map _ _
    change (Multiset.map (fun u : Fin j → B ↦
        ((s (Fin.last j)).map fun α ↦ Fin.snoc (α := fun _ ↦ B) u α).card)
        (multisetPiFin fun i : Fin j ↦ s i.castSucc)).sum = _
    rw [hcomp, Multiset.map_const', Multiset.sum_replicate, smul_eq_mul, ih]

private lemma map_multisetPiFin_map {k : ℕ} {B C : Type*} (s : Fin k → Multiset B) (f : B → C) :
    multisetPiFin (fun i ↦ (s i).map f) = (multisetPiFin s).map (fun u i ↦ f (u i)) := by
  induction k with
  | zero =>
    simp only [multisetPiFin_zero, Multiset.map_singleton]
    congr 1; exact funext fun i ↦ Fin.elim0 i
  | succ j ih =>
    rw [multisetPiFin_succ, multisetPiFin_succ, Multiset.map_bind, ih, Multiset.bind_map]
    refine Multiset.bind_congr fun u _ ↦ ?_
    rw [Multiset.map_map, Multiset.map_map]
    refine Multiset.map_congr rfl fun α _ ↦ ?_
    funext i; induction i using Fin.lastCases <;> simp

private lemma prod_multiset_X_sub_C_resultant {B : Type*} [CommRing B] [Nontrivial B]
    (s : Multiset B) (h : B[X]) :
    Polynomial.resultant ((s.map fun α ↦ X - C α).prod) h = (s.map fun α ↦ h.eval α).prod := by
  induction s using Multiset.induction with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero]
    change Polynomial.resultant (1 : B[X]) h (1 : B[X]).natDegree h.natDegree = 1
    rw [Polynomial.natDegree_one, Polynomial.resultant_one_left]
    simp
  | cons α s ih =>
    let P : B[X] := (X - C α) * (s.map fun β ↦ X - C β).prod
    have hp : ((α ::ₘ s).map fun β ↦ X - C β).prod = P := by simp [P]
    have hres : Polynomial.resultant (((α ::ₘ s).map fun β ↦ X - C β).prod) h =
        Polynomial.resultant P h := hp ▸ rfl
    have hm1 : (X - C α).Monic := Polynomial.monic_X_sub_C α
    have hm2 : (s.map fun β ↦ X - C β).prod.Monic :=
      Polynomial.monic_multiset_prod_of_monic s (fun β ↦ X - C β) fun _ _ ↦
        Polynomial.monic_X_sub_C _
    have hne : (X - C α).leadingCoeff * (s.map fun β ↦ X - C β).prod.leadingCoeff ≠ 0 := by
      rw [hm1.leadingCoeff, hm2.leadingCoeff, mul_one]; exact one_ne_zero
    rw [hres, Multiset.map_cons, Multiset.prod_cons]
    change Polynomial.resultant P h P.natDegree h.natDegree = _
    dsimp only [P]
    rw [Polynomial.natDegree_mul' hne, Polynomial.resultant_mul_left _ _ h h.natDegree le_rfl,
      Polynomial.natDegree_X_sub_C, Polynomial.resultant_X_sub_C_left _ _ _ le_rfl, ih]

/-- Iterated resultant product formula (`rem:iterated`, `eq:bigresultant`) for arbitrary monic
polynomials `f i` splitting into root multisets `roots i` (counted with multiplicity). -/
theorem map_iteratedResultant_eq_prod_multisetPi {k : ℕ} {R S B : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [CommRing B] [Nontrivial B] (φ : R →+* B) (ψ : S →+* B)
    (hcomm : ∀ r : R, ψ (algebraMap R S r) = φ r) (f : Fin k → R[X]) (hf : ∀ i, (f i).Monic)
    (roots : Fin k → Multiset B)
    (hsplit : ∀ i, (f i).map φ = ((roots i).map fun α ↦ X - C α).prod)
    (g : MvPolynomial (Fin k) S) :
    ψ (iteratedResultant f g) =
      ((multisetPiFin roots).map fun u ↦ MvPolynomial.eval₂ ψ u g).prod := by
  induction k with
  | zero =>
    simp only [iteratedResultant_zero, multisetPiFin_zero, Multiset.map_singleton,
      Multiset.prod_singleton, ← MvPolynomial.eval₂_id]
    have hev := MvPolynomial.map_eval₂Hom (RingHom.id S) Fin.elim0 ψ g
    rw [show (fun i : Fin 0 ↦ ψ (Fin.elim0 i)) = Fin.elim0 from funext fun i ↦ Fin.elim0 i]
      at hev
    simpa [Subsingleton.elim (Fin.elim0 : Fin 0 → B) default,
      Subsingleton.elim (Fin.elim0 : Fin 0 → S) default] using hev
  | succ j ih =>
    let g0 := Polynomial.resultant
      ((f (Fin.last j)).map (algebraMap R (MvPolynomial (Fin j) S))) (finLastPolyEquiv S j g)
    rw [iteratedResultant_succ]; change ψ (iteratedResultant _ g0) = _
    rw [ih (fun i ↦ f i.castSucc) (fun i ↦ hf i.castSucc) (fun i ↦ roots i.castSucc)
      (fun i ↦ hsplit i.castSucc) g0]
    have hinner (u : Fin j → B) : MvPolynomial.eval₂ ψ u g0 =
        ((roots (Fin.last j)).map fun α ↦ MvPolynomial.eval₂ ψ (Fin.snoc u α) g).prod := by
      let ev := MvPolynomial.eval₂Hom ψ u
      have hcomm_ev : ev.comp (algebraMap R (MvPolynomial (Fin j) S)) = φ :=
        RingHom.ext fun r ↦ by
          change MvPolynomial.eval₂ ψ u (MvPolynomial.C (algebraMap R S r)) = φ r
          rw [MvPolynomial.eval₂_C, hcomm r]
      have hflast : ((f (Fin.last j)).map (algebraMap R (MvPolynomial (Fin j) S))).map ev =
          (f (Fin.last j)).map φ := by rw [Polynomial.map_map, hcomm_ev]
      have : Nontrivial (MvPolynomial (Fin j) S) := ev.domain_nontrivial
      change ev g0 = _
      rw [show ev g0 = Polynomial.resultant ((f (Fin.last j)).map φ)
          ((finLastPolyEquiv S j g).map ev) from by
        rw [← hflast]; exact resultant_map_monic ev ((hf (Fin.last j)).map _) _,
        hsplit (Fin.last j), prod_multiset_X_sub_C_resultant]
      refine congrArg Multiset.prod (Multiset.map_congr rfl fun α _ ↦ ?_)
      have hα : ((Polynomial.evalRingHom α).comp (Polynomial.mapRingHom ev)).comp
          (finLastPolyEquiv S j).toRingHom = MvPolynomial.eval₂Hom ψ (Fin.snoc u α) :=
        MvPolynomial.ringHom_ext (fun _ ↦ by simp [ev]) fun i ↦ by
          induction i using Fin.lastCases <;> simp [ev]
      exact congrArg (fun h ↦ h g) hα
    rw [multisetPiFin_succ, Multiset.map_bind, Multiset.prod_bind]
    simp_rw [Multiset.map_map]
    exact congrArg Multiset.prod (Multiset.map_congr rfl fun u _ ↦ hinner u)

/-- Iterated resultant product formula (`rem:iterated`, `eq:bigresultant`) for arbitrary monic
polynomials over any algebraically closed field $K$. -/
theorem map_iteratedResultant_eq_prod_roots {k : ℕ} {R S K : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Field K] [IsAlgClosed K] (φ : R →+* K) (ψ : S →+* K)
    (hcomm : ∀ r : R, ψ (algebraMap R S r) = φ r) (f : Fin k → R[X]) (hf : ∀ i, (f i).Monic)
    (g : MvPolynomial (Fin k) S) :
    ψ (iteratedResultant f g) =
      ((multisetPiFin fun i ↦ ((f i).map φ).roots).map fun u ↦ MvPolynomial.eval₂ ψ u g).prod :=
  map_iteratedResultant_eq_prod_multisetPi φ ψ hcomm f hf _
    (fun i ↦ (IsAlgClosed.splits ((f i).map φ)).eq_prod_roots_of_monic ((hf i).map φ)) g

private lemma prod_multisetPiFin_coe {k : ℕ} {B C : Type*} [CommMonoid C]
    (s : Fin k → Finset B) (F : (Fin k → B) → C) :
    ((multisetPiFin fun i ↦ (s i).val).map F).prod = ∏ u ∈ Fintype.piFinset s, F u := by
  classical
  induction k with
  | zero =>
    simp only [multisetPiFin_zero, Multiset.map_singleton, Multiset.prod_singleton,
      Fintype.piFinset_of_isEmpty, Finset.univ_unique, Finset.prod_singleton]
    rfl
  | succ j ih =>
    rw [multisetPiFin_succ, Multiset.map_bind, Multiset.prod_bind]
    have hstep :
        (Multiset.map (fun u ↦ (Multiset.map F ((s (Fin.last j)).val.map
            fun α ↦ Fin.snoc u α)).prod) (multisetPiFin fun i ↦ (s i.castSucc).val)) =
          (multisetPiFin fun i ↦ (s i.castSucc).val).map
            fun u ↦ ∏ α ∈ s (Fin.last j), F (Fin.snoc u α) := by
      refine Multiset.map_congr rfl fun u _ ↦ ?_
      rw [Multiset.map_map]; rfl
    rw [hstep, ih (fun i ↦ s i.castSucc), ← Finset.prod_product']
    refine Finset.prod_bij (fun p _ ↦ Fin.snoc p.1 p.2) (fun p hp ↦ ?_)
      (fun _ _ _ _ h ↦ Prod.ext (Fin.snoc_inj.mp h).1 (Fin.snoc_inj.mp h).2)
      (fun u hu ↦ ?_) (fun _ _ ↦ rfl)
    · rw [Finset.mem_product, Fintype.mem_piFinset] at hp; rw [Fintype.mem_piFinset]
      intro i; induction i using Fin.lastCases <;> simp [hp.1, hp.2]
    · rw [Fintype.mem_piFinset] at hu
      exact ⟨(fun i : Fin j ↦ u i.castSucc, u (Fin.last j)), Finset.mem_product.mpr
        ⟨Fintype.mem_piFinset.mpr fun i ↦ hu i.castSucc, hu (Fin.last j)⟩,
        funext fun i ↦ by induction i using Fin.lastCases <;> simp⟩

/-- Specialization of `map_iteratedResultant_eq_prod_multisetPi` when each monic polynomial `f i`
splits over a `Finset B`. -/
theorem map_iteratedResultant_eq_prod_piFinset {k : ℕ} {R S B : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [CommRing B] [Nontrivial B] (φ : R →+* B) (ψ : S →+* B)
    (hcomm : ∀ r : R, ψ (algebraMap R S r) = φ r) (f : Fin k → R[X]) (hf : ∀ i, (f i).Monic)
    (rootsSet : Fin k → Finset B) (hsplit : ∀ i, (f i).map φ = ∏ α ∈ rootsSet i, (X - C α))
    (g : MvPolynomial (Fin k) S) :
    ψ (iteratedResultant f g) =
      ∏ u ∈ Fintype.piFinset rootsSet, MvPolynomial.eval₂ ψ u g := by
  rw [map_iteratedResultant_eq_prod_multisetPi φ ψ hcomm f hf (fun i ↦ (rootsSet i).val)
    (fun i ↦ by simpa [Multiset.map_map] using hsplit i) g]
  exact prod_multisetPiFin_coe rootsSet (fun u ↦ MvPolynomial.eval₂ ψ u g)

private lemma coeff_resultant_natDegree_le {R : Type*} [CommRing R] {j d : ℕ}
    (f : R[X]) (g : MvPolynomial (Fin (j + 1)) R[X])
    (hg : ∀ c : Fin (j + 1) →₀ ℕ, (g.coeff c).natDegree ≤ d) :
    ∀ c : Fin j →₀ ℕ,
      ((Polynomial.resultant (f.map (algebraMap R (MvPolynomial (Fin j) R[X])))
        (finLastPolyEquiv R[X] j g)).coeff c).natDegree ≤ f.natDegree * d := by
  classical
  let p := f.map (algebraMap R (MvPolynomial (Fin j) R[X]))
  let q := finLastPolyEquiv R[X] j g
  have hcell (i k : Fin (p.natDegree + q.natDegree)) (c₀ : Fin j →₀ ℕ) :
      ((Polynomial.sylvester p q p.natDegree q.natDegree k i).coeff c₀).natDegree ≤
        if i.1 < p.natDegree then d else 0 := by
    split_ifs with hip
    · rw [show i = Fin.castAdd q.natDegree ⟨i.1, hip⟩ from Fin.ext rfl]
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]; split_ifs
      · have hq : (q.coeff (k.1 - i.1)).coeff c₀ =
            g.coeff ((c₀.optionElim (k.1 - i.1)).mapDomain finSuccEquivLast.symm) := by
          have h1 : q.coeff (k.1 - i.1) = ((MvPolynomial.optionEquivLeft R[X] (Fin j))
              (MvPolynomial.rename finSuccEquivLast g)).coeff (k.1 - i.1) := rfl
          rw [h1, MvPolynomial.optionEquivLeft_coeff_coeff,
            ← MvPolynomial.coeff_rename_mapDomain finSuccEquivLast.symm
              finSuccEquivLast.symm.injective (MvPolynomial.rename finSuccEquivLast g)]
          simp [MvPolynomial.rename_rename]
        rw [hq]; exact hg _
      · simp
    · let j₀ : Fin q.natDegree := ⟨i.1 - p.natDegree, by omega⟩
      rw [show i = Fin.natAdd p.natDegree j₀ from Fin.ext (by simp [j₀]; omega)]
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]; split_ifs
      · have hpc : (p.coeff (k.1 - j₀.1)).coeff c₀ =
            if 0 = c₀ then Polynomial.C (f.coeff (k.1 - j₀.1)) else 0 := by
          simp [p, Polynomial.coeff_map, MvPolynomial.coeff_C]
        rw [hpc]; split_ifs <;> simp
      · simp
  intro c; rw [Polynomial.resultant, Matrix.det_apply, MvPolynomial.coeff_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ ↦ ?_
  rw [show (Equiv.Perm.sign σ • ∏ i : Fin (p.natDegree + q.natDegree),
      Polynomial.sylvester p q p.natDegree q.natDegree (σ i) i).coeff c =
      ((Equiv.Perm.sign σ : ℤ) : R[X]) * (∏ i : Fin (p.natDegree + q.natDegree),
        Polynomial.sylvester p q p.natDegree q.natDegree (σ i) i).coeff c from by
    rw [Units.smul_def, zsmul_eq_mul, ← MvPolynomial.coeff_C_mul]; rfl]
  refine (Polynomial.natDegree_mul_le).trans ?_
  rw [show ((Equiv.Perm.sign σ : ℤ) : R[X]).natDegree = 0 from by simp, zero_add]
  have hprod : ∀ (s : Finset (Fin (p.natDegree + q.natDegree))) (c' : Fin j →₀ ℕ),
      ((∏ i ∈ s, Polynomial.sylvester p q p.natDegree q.natDegree (σ i) i).coeff c').natDegree ≤
        (s.filter fun i ↦ i.1 < p.natDegree).card * d := by
    intro s; induction s using Finset.induction with
    | empty => intro c'; simp only [Finset.prod_empty, MvPolynomial.coeff_one]; split_ifs <;> simp
    | insert a s ha ih =>
      intro c'; rw [Finset.prod_insert ha, MvPolynomial.coeff_mul]
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun xy _ ↦
        (Polynomial.natDegree_mul_le).trans ?_
      have hc := hcell a (σ a) xy.1; have hi := ih xy.2
      rw [Finset.filter_insert]; split_ifs at hc ⊢ with hap
      · rw [Finset.card_insert_of_notMem (by simp [ha]), Nat.add_mul, one_mul]; omega
      · omega
  have hsub : (Finset.univ.filter fun i : Fin (p.natDegree + q.natDegree) ↦ i.1 < p.natDegree) ⊆
      Finset.univ.image (Fin.castAdd q.natDegree) := fun i hi ↦
    Finset.mem_image.mpr ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
  exact (hprod Finset.univ c).trans (Nat.mul_le_mul_right d ((Finset.card_le_card hsub).trans (by
    rw [Finset.card_image_of_injective _ (Fin.castAdd_injective _ _), Finset.card_fin]
    exact Polynomial.natDegree_map_le)))

/-- Degree bound in $w$ for `iteratedResultant` when $g \in R[w][u_1, \dots, u_k]$ has
coefficients of $w$-degree at most $d$ (`rem:iterated`). -/
theorem natDegree_iteratedResultant_le {k : ℕ} {R : Type*} [CommRing R]
    (f : Fin k → R[X]) (g : MvPolynomial (Fin k) R[X]) {d : ℕ}
    (hg : ∀ c : Fin k →₀ ℕ, (g.coeff c).natDegree ≤ d) :
    (iteratedResultant f g).natDegree ≤ d * ∏ i : Fin k, (f i).natDegree := by
  induction k generalizing d with
  | zero =>
    simp only [iteratedResultant_zero, Finset.univ_eq_empty, Finset.prod_empty, mul_one,
      MvPolynomial.eval_eq]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun c _ ↦ ?_
    rw [Finset.prod_eq_one (fun i _ ↦ Fin.elim0 i), mul_one]; exact hg c
  | succ j ih =>
    rw [iteratedResultant_succ, Fin.prod_univ_castSucc]
    exact (ih (fun i ↦ f i.castSucc) _ (coeff_resultant_natDegree_le _ g hg)).trans_eq (by ring)

private lemma natDegree_multiset_prod_eq_sum {K : Type*} [Field K] (s : Multiset K[X])
    (hs : ∀ p ∈ s, p ≠ 0) : s.prod.natDegree = (s.map Polynomial.natDegree).sum := by
  induction s using Multiset.induction with
  | empty => simp
  | cons p s ih =>
    have hp : p ≠ 0 := hs p (Multiset.mem_cons_self _ _)
    have hs' : ∀ q ∈ s, q ≠ 0 := fun q hq ↦ hs q (Multiset.mem_cons_of_mem hq)
    have hprod : s.prod ≠ 0 :=
      Multiset.prod_ne_zero fun h0 ↦ hs' 0 h0 rfl
    rw [Multiset.prod_cons, Polynomial.natDegree_mul hp hprod, Multiset.map_cons,
      Multiset.sum_cons, ih hs']

/-- Exact degree in $w$ for `iteratedResultant` when each monic $f_i$ splits into a root
multiset over a field $K$ and the degree-$d$ coefficient in $w$ is nonzero at every root tuple
(`rem:iterated`). -/
theorem natDegree_iteratedResultant_eq_of_coeff_ne_zero {k : ℕ} {R K : Type*} [CommRing R]
    [Field K] [Algebra R K] [FaithfulSMul R K] (f : Fin k → R[X]) (hf : ∀ i, (f i).Monic)
    (g : MvPolynomial (Fin k) R[X]) {d : ℕ} (hg : ∀ c : Fin k →₀ ℕ, (g.coeff c).natDegree ≤ d)
    (roots : Fin k → Multiset K)
    (hsplit : ∀ i, (f i).map (algebraMap R K) = ((roots i).map fun α ↦ X - C α).prod)
    (hne : ∀ u ∈ multisetPiFin roots, (MvPolynomial.eval (fun i ↦ Polynomial.C (u i))
      (MvPolynomial.map (Polynomial.mapRingHom (algebraMap R K)) g)).coeff d ≠ 0) :
    (iteratedResultant f g).natDegree = d * ∏ i : Fin k, (f i).natDegree := by
  let ιR := algebraMap R K; let ιP := Polynomial.mapRingHom ιR
  have hmap := map_iteratedResultant_eq_prod_multisetPi (Polynomial.C.comp ιR) ιP
    (fun r ↦ by simp [ιP, Polynomial.algebraMap_eq]) f hf
    (fun i ↦ (roots i).map Polynomial.C) (fun i ↦ by
      rw [← Polynomial.map_map, hsplit i, Polynomial.map_multiset_prod, Multiset.map_map,
        Multiset.map_map]
      exact congrArg Multiset.prod (Multiset.map_congr rfl fun α _ ↦ by
        simp [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C])) g
  rw [← Polynomial.natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective R K)]
  change (ιP (iteratedResultant f g)).natDegree = _
  rw [hmap, map_multisetPiFin_map, Multiset.map_map]
  have hev : (Multiset.map ((fun u ↦ MvPolynomial.eval₂ ιP u g) ∘ fun u i ↦ Polynomial.C (u i))
        (multisetPiFin roots)) =
      (multisetPiFin roots).map (fun u ↦
        MvPolynomial.eval (fun i ↦ Polynomial.C (u i)) (MvPolynomial.map ιP g)) :=
    Multiset.map_congr rfl fun u _ ↦ by simp [MvPolynomial.eval_map]
  rw [hev]
  have hdeg (u : Fin k → K) (hu : u ∈ multisetPiFin roots) :
      (MvPolynomial.eval (fun i ↦ Polynomial.C (u i)) (MvPolynomial.map ιP g)).natDegree = d := by
    refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ (hne u hu)
    rw [MvPolynomial.eval_eq]; refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun c _ ↦ ?_
    change ((MvPolynomial.map ιP g).coeff c * ∏ i ∈ c.support, Polynomial.C (u i) ^ c i).natDegree
      ≤ d
    rw [MvPolynomial.coeff_map]; refine (Polynomial.natDegree_mul_le).trans ?_
    have h0 : (∏ i ∈ c.support, (Polynomial.C (u i) : K[X]) ^ c i).natDegree ≤ 0 :=
      (Polynomial.natDegree_prod_le _ _).trans (by simp)
    have h1 : (ιP (g.coeff c)).natDegree ≤ d := Polynomial.natDegree_map_le.trans (hg c)
    omega
  have hcard (i : Fin k) : (roots i).card = (f i).natDegree := by
    rw [← (hf i).natDegree_map ιR, hsplit i,
      natDegree_multiset_prod_eq_sum _ (fun p hp ↦ by
        obtain ⟨α, _, rfl⟩ := Multiset.mem_map.mp hp
        exact Polynomial.X_sub_C_ne_zero α),
      Multiset.map_map]
    have h1 : (Polynomial.natDegree ∘ fun α : K ↦ X - C α) = fun _ ↦ 1 :=
      funext fun α ↦ Polynomial.natDegree_X_sub_C α
    rw [h1, Multiset.map_const', Multiset.sum_replicate, smul_eq_mul, mul_one]
  rw [natDegree_multiset_prod_eq_sum _ (fun p hp ↦ by
      obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.mp hp
      exact fun h0 ↦ absurd (by rw [h0, Polynomial.coeff_zero]) (hne u hu)),
    Multiset.map_map]
  have hsum : ((multisetPiFin roots).map (Polynomial.natDegree ∘ fun u ↦
      MvPolynomial.eval (fun i ↦ Polynomial.C (u i)) (MvPolynomial.map ιP g))).sum =
      ((multisetPiFin roots).map fun _ ↦ d).sum :=
    congrArg Multiset.sum (Multiset.map_congr rfl fun u hu ↦ hdeg u hu)
  rw [hsum, Multiset.map_const', Multiset.sum_replicate, smul_eq_mul, card_multisetPiFin]
  simp_rw [hcard]; ring

/-- Exact degree in $w$ for `iteratedResultant` over an algebraically closed field $K$ when the
degree-$d$ coefficient in $w$ is nonzero at every root tuple (`rem:iterated`). -/
theorem natDegree_iteratedResultant_eq_of_coeff_ne_zero_algClosed {k : ℕ} {R K : Type*}
    [CommRing R] [Field K] [IsAlgClosed K] [Algebra R K] [FaithfulSMul R K] (f : Fin k → R[X])
    (hf : ∀ i, (f i).Monic) (g : MvPolynomial (Fin k) R[X]) {d : ℕ}
    (hg : ∀ c : Fin k →₀ ℕ, (g.coeff c).natDegree ≤ d)
    (hne : ∀ u ∈ multisetPiFin fun i ↦ ((f i).map (algebraMap R K)).roots,
      (MvPolynomial.eval (fun i ↦ Polynomial.C (u i))
        (MvPolynomial.map (Polynomial.mapRingHom (algebraMap R K)) g)).coeff d ≠ 0) :
    (iteratedResultant f g).natDegree = d * ∏ i : Fin k, (f i).natDegree :=
  natDegree_iteratedResultant_eq_of_coeff_ne_zero f hf g hg _
    (fun i ↦ (IsAlgClosed.splits ((f i).map (algebraMap R K))).eq_prod_roots_of_monic
      ((hf i).map (algebraMap R K))) hne

private lemma prod_piFinset_C_image {k : ℕ} {K S : Type*} [Field K] [DecidableEq K] [CommRing S]
    (rootsSet : Fin k → Finset K) (F : (Fin k → K[X]) → S) (G : (Fin k → K) → S)
    (hFG : ∀ u ∈ Fintype.piFinset rootsSet, F (fun i ↦ Polynomial.C (u i)) = G u) :
    (∏ u ∈ Fintype.piFinset fun i ↦ (rootsSet i).image Polynomial.C, F u) =
      ∏ u ∈ Fintype.piFinset rootsSet, G u := by
  classical
  symm
  refine Finset.prod_bij (fun u _ i ↦ Polynomial.C (u i))
    (fun u hu ↦ Fintype.mem_piFinset.mpr fun i ↦
      Finset.mem_image_of_mem _ (Fintype.mem_piFinset.mp hu i))
    (fun _ _ _ _ h ↦ funext fun i ↦ Polynomial.C_injective (congrFun h i))
    (fun v hv ↦ by
      simp only [Fintype.mem_piFinset, Finset.mem_image] at hv
      choose u hu hC using hv; exact ⟨u, Fintype.mem_piFinset.mpr hu, funext hC⟩)
    fun u hu ↦ (hFG u hu).symm

end ResultantBasics

/-! ### Section 3.1: Unit circle sign formula, master lemma, and tuple counts -/

section UnitCircleAndMaster

private lemma sum_card_Ioi (n : ℕ) : (∑ a : Fin n, (Finset.Ioi a).card) = n.choose 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hcast (a : Fin n) : (Finset.Ioi a.castSucc).card = (Finset.Ioi a).card + 1 := by
      simp only [Fin.card_Ioi, Fin.val_castSucc]; omega
    rw [Fin.sum_univ_castSucc,
      show (Finset.Ioi (Fin.last n)).card = 0 from by simp [Fin.card_Ioi], add_zero,
      Finset.sum_congr rfl (fun a _ ↦ hcast a), Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_fin, smul_eq_mul, mul_one, ih]
    simp [Nat.choose_succ_succ, add_comm]

private lemma prod_Ioi_mul_eq_prod_pow {N : ℕ} {R : Type*} [CommMonoid R] (u : Fin N → R) :
    (∏ a : Fin N, ∏ b ∈ Finset.Ioi a, u a * u b) = ∏ a : Fin N, u a ^ (N - 1) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc,
      show (Finset.Ioi (Fin.last n)).prod (fun b ↦ u (Fin.last n) * u b) = 1 from by
        have h : Finset.Ioi (Fin.last n) = ∅ := by ext b; simp [Fin.le_last b]
        simp [h], mul_one]
    have hsplit (a : Fin n) : (∏ b ∈ Finset.Ioi a.castSucc, u a.castSucc * u b) =
        (∏ b ∈ Finset.Ioi a, u a.castSucc * u b.castSucc) * (u a.castSucc * u (Fin.last n)) := by
      have hset :
          Finset.Ioi a.castSucc = insert (Fin.last n) ((Finset.Ioi a).image Fin.castSucc) := by
        ext b; induction b using Fin.lastCases with
        | last => simp [Fin.castSucc_lt_last]
        | cast x => simp [Fin.castSucc_lt_castSucc_iff, Fin.le_last]
      rw [hset, Finset.prod_insert (by simp), Finset.prod_image (fun _ _ _ _ h ↦
        Fin.castSucc_inj.mp h), mul_comm]
    have h1 : (∏ a : Fin n, (∏ b ∈ Finset.Ioi a, u a.castSucc * u b.castSucc) *
        (u a.castSucc * u (Fin.last n))) = (∏ a : Fin n, u a.castSucc ^ (n - 1)) *
          ((∏ a : Fin n, u a.castSucc) * u (Fin.last n) ^ n) := by
      rw [Finset.prod_mul_distrib, ih (fun a ↦ u a.castSucc), Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_fin]
    have hpow : ∏ a : Fin n, u a.castSucc ^ n =
        (∏ a : Fin n, u a.castSucc ^ (n - 1)) * ∏ a : Fin n, u a.castSucc := by
      cases n with | zero => simp | succ m =>
        rw [← Finset.prod_mul_distrib, Nat.succ_sub_one]
        exact Finset.prod_congr rfl fun a _ ↦ pow_succ _ m
    rw [Finset.prod_congr rfl (fun a _ ↦ hsplit a), h1, Nat.succ_sub_one, hpow]; ac_rfl

/-- Unit circle sign formula (`lem:sign`, `eq:sign_formula`): for $N \ge 1$ and points
$u_0 = 1, u_1, \dots, u_{N-1}$ on the unit circle,
$\Delta(u)^2 = (-1)^{\binom{N}{2}} |\Delta(u)|^2 \prod_{a=0}^{N-1} u_a^{N-1}$. -/
theorem vandermondeProd_sq_unitCircle {N : ℕ} (hN : 1 ≤ N) {u : Fin N → ℂ}
    (hu0 : u ⟨0, hN⟩ = 1) (hu : ∀ a : Fin N, ‖u a‖ = 1) :
    vandermondeProd u ^ 2 = (-1 : ℂ) ^ N.choose 2 *
      (Complex.normSq (vandermondeProd u) : ℂ) * ∏ a : Fin N, u a ^ (N - 1) := by
  have hconj (a : Fin N) : u a * (starRingEnd ℂ) (u a) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu a, one_pow, Complex.ofReal_one]
  have hprod_conj : (∏ a : Fin N, ∏ b ∈ Finset.Ioi a, u a * u b) *
      (starRingEnd ℂ) (vandermondeProd u) = (-1 : ℂ) ^ N.choose 2 * vandermondeProd u := by
    rw [vandermondeProd_def, map_prod, ← Finset.prod_mul_distrib]
    have hinner (a : Fin N) : (∏ b ∈ Finset.Ioi a, u a * u b) *
        (starRingEnd ℂ) (∏ b ∈ Finset.Ioi a, (u a - u b)) =
          (-1 : ℂ) ^ (Finset.Ioi a).card * ∏ b ∈ Finset.Ioi a, (u a - u b) := by
      rw [map_prod, ← Finset.prod_mul_distrib, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun b _ ↦ ?_
      calc (u a * u b) * (starRingEnd ℂ) (u a - u b)
          = u b * (u a * (starRingEnd ℂ) (u a)) - u a * (u b * (starRingEnd ℂ) (u b)) := by
            rw [map_sub]; ring
        _ = (-1 : ℂ) * (u a - u b) := by rw [hconj a, hconj b]; ring
    simp_rw [hinner]; rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, sum_card_Ioi N]
  have hmul : (∏ a : Fin N, u a ^ (N - 1)) * (Complex.normSq (vandermondeProd u) : ℂ) =
      (-1 : ℂ) ^ N.choose 2 * vandermondeProd u ^ 2 := by
    rw [← prod_Ioi_mul_eq_prod_pow, ← Complex.mul_conj]
    linear_combination vandermondeProd u * hprod_conj
  have hsq : ((-1 : ℂ) ^ N.choose 2) * ((-1 : ℂ) ^ N.choose 2) = 1 := by
    rw [← pow_two, ← pow_mul, mul_comm, pow_mul]; simp
  calc vandermondeProd u ^ 2 = (u ⟨0, hN⟩ ^ (N - 1)) * vandermondeProd u ^ 2 := by
        rw [hu0, one_pow, one_mul]
    _ = (-1 : ℂ) ^ N.choose 2 * ((-1 : ℂ) ^ N.choose 2 * vandermondeProd u ^ 2) := by
        rw [hu0, one_pow, one_mul, ← mul_assoc, hsq, one_mul]
    _ = (-1 : ℂ) ^ N.choose 2 * (Complex.normSq (vandermondeProd u) : ℂ) *
          ∏ a : Fin N, u a ^ (N - 1) := by rw [← hmul]; ring

private noncomputable def finOptionEquiv {N : ℕ} (hN : 1 ≤ N) :
    Fin N ≃ Option (Fin (N - 1)) where
  toFun a := if ha : a.1 = 0 then none else some ⟨a.1 - 1, by omega⟩
  invFun o := match o with | none => ⟨0, hN⟩ | some i => ⟨i.1 + 1, by omega⟩
  left_inv a := by by_cases ha : a.1 = 0 <;> simp [ha, Fin.ext_iff]; omega
  right_inv o := by cases o <;> simp

/-- Unit circle sign formula specialized to `oneConsFin u`. -/
theorem vandermondeProd_oneConsFin_sq {N : ℕ} (u : Fin (N - 1) → ℂ)
    (hu : ∀ i : Fin (N - 1), ‖u i‖ = 1) :
    vandermondeProd (oneConsFin u) ^ 2 = (-1 : ℂ) ^ N.choose 2 *
      (Complex.normSq (vandermondeProd (oneConsFin u)) : ℂ) *
        ∏ i : Fin (N - 1), u i ^ (N - 1) := by
  by_cases hN : 1 ≤ N
  · have hu_ext : ∀ a : Fin N, ‖oneConsFin u a‖ = 1 := fun a ↦ by
      by_cases ha : a.1 = 0
      · rw [show a = ⟨0, hN⟩ from Fin.ext ha, oneConsFin_zero hN, norm_one]
      · let i : Fin (N - 1) := ⟨a.1 - 1, by omega⟩
        rw [show a = ⟨i.1 + 1, by omega⟩ from Fin.ext (by simp [i]; omega), oneConsFin_succ hN]
        exact hu i
    have hprod_ext :
        (∏ a : Fin N, oneConsFin u a ^ (N - 1)) = ∏ i : Fin (N - 1), u i ^ (N - 1) := by
      let e := (finOptionEquiv hN).symm
      rw [← Fintype.prod_equiv e (fun o ↦ oneConsFin u (e o) ^ (N - 1)) _ (fun _ ↦ rfl),
        Fintype.prod_option, show oneConsFin u (e none) ^ (N - 1) = 1 from by
          change oneConsFin u ⟨0, hN⟩ ^ (N - 1) = 1; rw [oneConsFin_zero hN, one_pow], one_mul]
      exact Finset.prod_congr rfl fun i _ ↦ by
        change oneConsFin u ⟨i.1 + 1, by omega⟩ ^ (N - 1) = _; rw [oneConsFin_succ hN]
    rw [← hprod_ext]; exact vandermondeProd_sq_unitCircle hN (oneConsFin_zero hN u) hu_ext
  · have hN0 : N = 0 := by omega
    subst hN0; simp [vandermondeProd_zero]

/-- The finite set $\mu_m = \{e^{2\pi i k / m} : 0 \le k < m\}$ of complex $m$-th roots of unity.
-/
noncomputable def muM (m : ℕ) : Finset ℂ :=
  (Finset.range m).image fun k : ℕ ↦ circleRoot m (k : ℤ)

theorem muM_def (m : ℕ) :
    muM m = (Finset.range m).image fun k : ℕ ↦ circleRoot m (k : ℤ) := by rfl

private lemma circleRoot_eq_iff {m : ℕ} (hm : 1 ≤ m) (z₁ z₂ : ℤ) :
    circleRoot m z₁ = circleRoot m z₂ ↔ (m : ℤ) ∣ z₁ - z₂ := by
  rw [circleRoot_def, circleRoot_def, Complex.exp_eq_exp_iff_exists_int]
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  constructor
  · rintro ⟨n, hn⟩; refine ⟨n, Int.cast_injective (mul_right_cancel₀ hpi ?_)⟩
    push_cast; have h := congrArg ((m : ℂ) * ·) hn
    rw [mul_div_cancel₀ _ hmC, mul_add, mul_div_cancel₀ _ hmC] at h; linear_combination h
  · rintro ⟨n, hn⟩; refine ⟨n, eq_add_of_sub_eq' ?_⟩
    have hC : ((z₁ : ℂ) - (z₂ : ℂ)) = (m : ℂ) * (n : ℂ) := by exact_mod_cast hn
    rw [← sub_div, show 2 * Real.pi * Complex.I * (z₁ : ℂ) - 2 * Real.pi * Complex.I * (z₂ : ℂ) =
      2 * Real.pi * Complex.I * ((z₁ : ℂ) - (z₂ : ℂ)) by ring, hC]; field_simp [hmC]

private lemma circleRoot_inj_Ico {m : ℕ} (hm : 1 ≤ m) {z₁ z₂ : ℤ}
    (hz₁ : 0 ≤ z₁ ∧ z₁ < m) (hz₂ : 0 ≤ z₂ ∧ z₂ < m)
    (heq : circleRoot m z₁ = circleRoot m z₂) : z₁ = z₂ := by
  obtain ⟨n, hn⟩ := (circleRoot_eq_iff hm z₁ z₂).mp heq
  have hn0 : n = 0 := by nlinarith
  subst hn0; linarith

/-- Cardinality of $\mu_m$ equals $m$ for $m \ge 1$. -/
theorem card_muM {m : ℕ} (hm : 1 ≤ m) : (muM m).card = m := by
  rw [muM_def, Finset.card_image_of_injOn fun k₁ hk₁ k₂ hk₂ h ↦ by
    rw [Finset.coe_range, Set.mem_Iio] at hk₁ hk₂
    exact Int.ofNat.inj (circleRoot_inj_Ico hm ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr hk₁⟩
      ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr hk₂⟩ h), Finset.card_range]

/-- Factorization $X^m - 1 = \prod_{z \in \mu_m} (X - z)$ in $\mathbb{C}[X]$ for $m \ge 1$. -/
theorem unitPolyQ_eq_prod_muM {m : ℕ} (hm : 1 ≤ m) :
    unitPolyQ m ℂ = ∏ z ∈ muM m, (X - C z) := by
  have hm0 : m ≠ 0 := by omega
  have hset : muM m = Polynomial.nthRootsFinset m (1 : ℂ) :=
    Finset.eq_of_subset_of_card_le (fun z hz ↦ by
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (by rwa [muM_def] at hz)
      rw [Polynomial.mem_nthRootsFinset (by omega)]; exact circleRoot_pow_eq_one hm0 k)
      (by rw [card_muM hm]; simpa [Polynomial.nthRootsFinset] using
        (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots m (1 : ℂ)))
  rw [unitPolyQ_def, hset]
  exact Polynomial.X_pow_sub_one_eq_prod (by omega : 0 < m) (Complex.isPrimitiveRoot_exp m hm0)

/-- Membership in $\mu_m$ characterizes the $m$-th roots of unity in $\mathbb{C}$ for $m \ge 1$.
-/
@[simp] theorem mem_muM_iff {m : ℕ} (hm : 1 ≤ m) {z : ℂ} : z ∈ muM m ↔ z ^ m = 1 := by
  constructor
  · intro hz; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (by rwa [muM_def] at hz)
    exact circleRoot_pow_eq_one (by omega) k
  · intro hz
    have hroot : Polynomial.IsRoot (unitPolyQ m ℂ) z := by simp [unitPolyQ_def, hz]
    rw [unitPolyQ_eq_prod_muM hm, Polynomial.IsRoot.def, Polynomial.eval_prod] at hroot
    obtain ⟨w, _, hzw⟩ := Finset.prod_eq_zero_iff.mp hroot
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hzw
    rwa [hzw]

private noncomputable def permLift {N : ℕ} (hN : 1 ≤ N) (σ : Equiv.Perm (Fin (N - 1))) :
    Equiv.Perm (Fin N) :=
  (finOptionEquiv hN).trans ((Equiv.optionCongr σ).trans (finOptionEquiv hN).symm)

private lemma oneConsFin_comp_perm {N : ℕ} {R : Type*} [One R] (hN : 1 ≤ N)
    (v : Fin (N - 1) → R) (σ : Equiv.Perm (Fin (N - 1))) :
    oneConsFin (v ∘ σ) = oneConsFin v ∘ permLift hN σ := by
  funext a; by_cases ha : a.1 = 0
  · rw [show a = ⟨0, hN⟩ from Fin.ext ha, oneConsFin_zero hN, Function.comp_apply,
      show permLift hN σ ⟨0, hN⟩ = ⟨0, hN⟩ from by simp [permLift, finOptionEquiv],
      oneConsFin_zero hN]
  · let i : Fin (N - 1) := ⟨a.1 - 1, by omega⟩
    have ha' : a = ⟨i.1 + 1, by omega⟩ := Fin.ext (by simp [i]; omega)
    rw [ha', oneConsFin_succ hN, Function.comp_apply, Function.comp_apply, ← ha',
      show permLift hN σ a = ⟨(σ i).1 + 1, by omega⟩ from by
        simp [permLift, finOptionEquiv, ha, i], oneConsFin_succ hN]

private lemma prod_unitCircle_ne_zero {N : ℕ} {u : Fin (N - 1) → ℂ} (h : ∀ i, ‖u i‖ = 1) :
    (∏ i : Fin (N - 1), u i ^ (N - 1)) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ fun hi0 ↦ by
    have hn := h i; rw [hi0, norm_zero] at hn; exact one_ne_zero hn.symm

/-- Master lemma, non-degenerate case (`lem:master` (a)): if $u \in \mu_m^{N-1}$ has
$1, u_1, \dots, u_{N-1}$ pairwise distinct, then $u$ is a unique permutation of $u(x)$ for a
unique $x \in \mathcal{A}(m, N)$, and $W_N(u; w) = (\prod_i u_i^{N-1})(w - r_x)$ with unique root
$w = r_x$. -/
theorem master_nondegenerate {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) {u : Fin (N - 1) → ℂ}
    (hu : ∀ i, u i ^ m = 1) (hinj : Function.Injective (oneConsFin u)) :
    (∃! x : Fin (N - 1) → ℤ,
      x ∈ alcove m N ∧ ∃ σ : Equiv.Perm (Fin (N - 1)), u = alcoveSubTupleC m x ∘ σ) ∧
      ∀ x ∈ alcove m N, ∀ σ : Equiv.Perm (Fin (N - 1)), u = alcoveSubTupleC m x ∘ σ →
        (∀ w : ℂ, evalAuxPolyW u w = (∏ i : Fin (N - 1), u i ^ (N - 1)) *
          (w - (alcoveRoot m x : ℂ))) ∧
        (∀ w : ℂ, evalAuxPolyW u w = 0 ↔ w = (alcoveRoot m x : ℂ)) := by
  have hex : ∃! x : Fin (N - 1) → ℤ,
      x ∈ alcove m N ∧ ∃ σ : Equiv.Perm (Fin (N - 1)), u = alcoveSubTupleC m x ∘ σ := by
    have hk (i : Fin (N - 1)) : ∃ k : ℕ, k < m ∧ circleRoot m (k : ℤ) = u i := by
      obtain ⟨k, hk, heq⟩ := Finset.mem_image.mp ((mem_muM_iff hm).mpr (hu i))
      exact ⟨k, Finset.mem_range.mp hk, heq⟩
    choose k hk_lt hk_eq using hk
    have hk_pos (i : Fin (N - 1)) : 0 < k i := by
      by_contra h0; have hk0 : k i = 0 := by omega
      have hidx := hinj (show oneConsFin u ⟨i.1 + 1, by omega⟩ = oneConsFin u ⟨0, hN⟩ by
        rw [oneConsFin_succ hN, oneConsFin_zero hN, ← hk_eq i, hk0]; simp)
      have hv : i.1 + 1 = 0 := congrArg Fin.val hidx; omega
    have hk_inj : Function.Injective k := fun i₁ i₂ heq ↦ by
      have hidx := hinj (show oneConsFin u ⟨i₁.1 + 1, by omega⟩ =
        oneConsFin u ⟨i₂.1 + 1, by omega⟩ by
        rw [oneConsFin_succ hN, oneConsFin_succ hN, ← hk_eq i₁, ← hk_eq i₂, heq])
      have hv : i₁.1 + 1 = i₂.1 + 1 := congrArg Fin.val hidx; exact Fin.ext (by omega)
    let y : Fin (N - 1) → ℤ := fun i ↦ (k i : ℤ)
    have hy_inj : Function.Injective y := fun _ _ h ↦ hk_inj (Int.ofNat.inj h)
    let S := Finset.univ.image y
    have hcard : S.card = N - 1 := by
      rw [Finset.card_image_of_injective _ hy_inj, Finset.card_fin]
    let x := fun i ↦ S.orderEmbOfFin hcard i
    have hx_mem : x ∈ alcove m N := mem_alcove_iff.mpr ⟨(S.orderEmbOfFin hcard).strictMono,
      fun i ↦ by
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (S.orderEmbOfFin_mem hcard i)
        change 0 < S.orderEmbOfFin hcard i ∧ S.orderEmbOfFin hcard i < (m : ℤ); rw [← hj]
        exact ⟨Int.natCast_pos.mpr (hk_pos j), Int.ofNat_lt.mpr (hk_lt j)⟩⟩
    have hmemS (i : Fin (N - 1)) : y i ∈ Set.range x := by
      rw [show Set.range x = (S : Set ℤ) from Finset.range_orderEmbOfFin S hcard]
      exact Finset.mem_image_of_mem y (Finset.mem_univ i)
    choose σFun hσFun using hmemS
    let σ : Equiv.Perm (Fin (N - 1)) := Equiv.ofBijective σFun
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun i₁ i₂ h ↦ hy_inj (by rw [← hσFun i₁, ← hσFun i₂, h]), rfl⟩)
    refine ⟨x, ⟨hx_mem, σ, funext fun i ↦ by
      rw [Function.comp_apply, alcoveSubTupleC_apply, show σ i = σFun i from rfl, hσFun i]
      exact (hk_eq i).symm⟩, ?_⟩
    rintro x' ⟨hx', σ', hu'⟩
    have hsame (i : Fin (N - 1)) : x' (σ' i) = x (σ i) := by
      have h1 : u i = circleRoot m (x' (σ' i)) := by
        simpa [Function.comp_apply, alcoveSubTupleC_apply] using congrFun hu' i
      have hb1 := (mem_alcove_iff.mp hx').2 (σ' i); have hb2 := (mem_alcove_iff.mp hx_mem).2 (σ i)
      exact circleRoot_inj_Ico hm ⟨le_of_lt hb1.1, hb1.2⟩ ⟨le_of_lt hb2.1, hb2.2⟩
        (by rw [← h1, show σ i = σFun i from rfl, hσFun i]; exact (hk_eq i).symm)
    have hrange : Set.range x' = Set.range x := Set.ext fun z ↦
      ⟨fun ⟨i, hi⟩ ↦ ⟨σ (σ'.symm i), by simpa [← hi] using (hsame (σ'.symm i)).symm⟩,
        fun ⟨i, hi⟩ ↦ ⟨σ' (σ.symm i), by simpa [← hi] using hsame (σ.symm i)⟩⟩
    exact (StrictMono.range_inj_of_wellFoundedLT (mem_alcove_iff.mp hx').1
      (mem_alcove_iff.mp hx_mem).1).mp hrange
  refine ⟨hex, fun x _ σ hux ↦ ?_⟩
  have hnorm_u (i : Fin (N - 1)) : ‖u i‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one (hu i) (by omega)
  have hnormSq_eq : Complex.normSq (vandermondeProd (oneConsFin u)) = alcoveRoot m x := by
    rw [hux, oneConsFin_comp_perm hN, normSq_vandermondeProd_comp_perm,
      oneConsFin_alcoveSubTupleC hN, ← alcoveRoot_eq_normSq_vandermondeProd]
  have hsq : ((-1 : ℂ) ^ N.choose 2) * ((-1 : ℂ) ^ N.choose 2) = 1 := by
    rw [← pow_two, ← pow_mul, mul_comm, pow_mul]; simp
  have haux_eq (w : ℂ) : evalAuxPolyW u w =
      (∏ i : Fin (N - 1), u i ^ (N - 1)) * (w - (alcoveRoot m x : ℂ)) := by
    rw [evalAuxPolyW_def, vandermondeProd_oneConsFin_sq u hnorm_u, hnormSq_eq]
    linear_combination -(alcoveRoot m x : ℂ) * (∏ i : Fin (N - 1), u i ^ (N - 1)) * hsq
  exact ⟨haux_eq, fun w ↦ by
    rw [haux_eq w, mul_eq_zero, sub_eq_zero]; simp [prod_unitCircle_ne_zero hnorm_u]⟩

/-- Master lemma, degenerate case (`lem:master` (b)): if two or more of
$1, u_1, \dots, u_{N-1}$ coincide, then $\Delta(1, u) = 0$ and $W_N(u; w) = (\prod_i u_i^{N-1}) w$
has unique root $w = 0$. -/
theorem master_degenerate {N m : ℕ} (hm : 1 ≤ m) {u : Fin (N - 1) → ℂ}
    (hu : ∀ i, u i ^ m = 1) (hnot : ¬ Function.Injective (oneConsFin u)) :
    (∀ w : ℂ, evalAuxPolyW u w = (∏ i : Fin (N - 1), u i ^ (N - 1)) * w) ∧
      (∀ w : ℂ, evalAuxPolyW u w = 0 ↔ w = 0) := by
  have haux (w : ℂ) : evalAuxPolyW u w = (∏ i : Fin (N - 1), u i ^ (N - 1)) * w := by
    rw [evalAuxPolyW_def, vandermondeProd_eq_zero_of_not_injective hnot, zero_pow two_ne_zero,
      mul_zero, sub_zero, mul_comm]
  have hnorm_u (i : Fin (N - 1)) : ‖u i‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one (hu i) (by omega)
  exact ⟨haux, fun w ↦ by rw [haux w, mul_eq_zero]; simp [prod_unitCircle_ne_zero hnorm_u]⟩

/-- Combined master dichotomy (`lem:master`) on $\mu_m^{N-1}$. -/
theorem master_dichotomy {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) {u : Fin (N - 1) → ℂ}
    (hu : ∀ i, u i ^ m = 1) :
    (Function.Injective (oneConsFin u) ∧ ∃! x : Fin (N - 1) → ℤ,
      x ∈ alcove m N ∧ (∃ σ : Equiv.Perm (Fin (N - 1)), u = alcoveSubTupleC m x ∘ σ) ∧
        ∀ w : ℂ, evalAuxPolyW u w = 0 ↔ w = (alcoveRoot m x : ℂ)) ∨
    (¬ Function.Injective (oneConsFin u) ∧ ∀ w : ℂ, evalAuxPolyW u w = 0 ↔ w = 0) := by
  by_cases hinj : Function.Injective (oneConsFin u)
  · left; obtain ⟨⟨x, ⟨hx_mem, σ, hux⟩, huniq⟩, hprop⟩ := master_nondegenerate hN hm hu hinj
    exact ⟨hinj, x, ⟨hx_mem, ⟨σ, hux⟩, (hprop x hx_mem σ hux).2⟩,
      fun y ⟨hy_mem, ⟨τ, huy⟩, _⟩ ↦ huniq y ⟨hy_mem, τ, huy⟩⟩
  · right; exact ⟨hinj, (master_degenerate hm hu hinj).2⟩

/-- The finite set $\mu_m^{N-1}$ of $(N-1)$-tuples of $m$-th roots of unity. -/
noncomputable def muMTuples (m N : ℕ) : Finset (Fin (N - 1) → ℂ) :=
  Fintype.piFinset fun _ : Fin (N - 1) ↦ muM m

theorem muMTuples_def (m N : ℕ) :
    muMTuples m N = Fintype.piFinset fun _ : Fin (N - 1) ↦ muM m := by rfl

@[simp] theorem mem_muMTuples_iff {m N : ℕ} (hm : 1 ≤ m) {u : Fin (N - 1) → ℂ} :
    u ∈ muMTuples m N ↔ ∀ i : Fin (N - 1), u i ^ m = 1 := by
  simp [muMTuples_def, Fintype.mem_piFinset, mem_muM_iff hm]

/-- Cardinality of $\mu_m^{N-1}$ equals $m^{N-1}$ for $m \ge 1$. -/
theorem card_muMTuples {m N : ℕ} (hm : 1 ≤ m) : (muMTuples m N).card = m ^ (N - 1) := by
  rw [muMTuples_def, Fintype.card_piFinset_const, card_muM hm]

private lemma alcoveSubTupleC_inj_ext {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) {x : Fin (N - 1) → ℤ}
    (hx : x ∈ alcove m N) : Function.Injective (oneConsFin (alcoveSubTupleC m x)) := by
  rw [oneConsFin_alcoveSubTupleC hN]; intro a b hab; simp only [alcoveTupleC_apply] at hab
  exact (strictMono_alcoveExtFin hN hx).injective
    (circleRoot_inj_Ico hm (alcoveExtFin_bounds hN hm hx a) (alcoveExtFin_bounds hN hm hx b) hab)

private lemma prod_alcovePerm {N m : ℕ} {B : Type*} [CommMonoid B] (hN : 1 ≤ N) (hm : 1 ≤ m)
    (F : (Fin (N - 1) → ℂ) → B) (G : (Fin (N - 1) → ℤ) × Equiv.Perm (Fin (N - 1)) → B)
    (hFG : ∀ x ∈ alcove m N, ∀ σ : Equiv.Perm (Fin (N - 1)),
      F (alcoveSubTupleC m x ∘ σ) = G ⟨x, σ⟩) :
    (∏ u ∈ (muMTuples m N).filter fun u ↦ Function.Injective (oneConsFin u), F u) =
      ∏ p ∈ alcove m N ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin (N - 1)))), G p := by
  classical
  have hmem : ∀ p ∈ alcove m N ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin (N - 1)))),
      (alcoveSubTupleC m p.1 ∘ p.2) ∈
        (muMTuples m N).filter fun u ↦ Function.Injective (oneConsFin u) := by
    rintro ⟨x, σ⟩ hp; rw [Finset.mem_filter, mem_muMTuples_iff hm]
    refine ⟨fun i ↦ by simpa [alcoveSubTupleC_apply] using
      circleRoot_pow_eq_one (by omega : m ≠ 0) (x (σ i)), ?_⟩
    rw [oneConsFin_comp_perm hN]
    exact (alcoveSubTupleC_inj_ext hN hm (Finset.mem_product.mp hp).1).comp
      (permLift hN σ).injective
  have hinj : ∀ p₁ ∈ alcove m N ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin (N - 1)))),
      ∀ p₂ ∈ alcove m N ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin (N - 1)))),
        alcoveSubTupleC m p₁.1 ∘ p₁.2 = alcoveSubTupleC m p₂.1 ∘ p₂.2 → p₁ = p₂ := by
    rintro ⟨x₁, σ₁⟩ hp₁ ⟨x₂, σ₂⟩ hp₂ heq
    have hx₁ := (Finset.mem_product.mp hp₁).1; have hx₂ := (Finset.mem_product.mp hp₂).1
    have hu₁ := (mem_muMTuples_iff hm).mp (Finset.mem_filter.mp (hmem ⟨x₁, σ₁⟩ hp₁)).1
    have hinj₁ := (Finset.mem_filter.mp (hmem ⟨x₁, σ₁⟩ hp₁)).2
    have hx_eq := (master_nondegenerate hN hm hu₁ hinj₁).1.unique ⟨hx₁, σ₁, rfl⟩ ⟨hx₂, σ₂, heq⟩
    subst hx_eq; refine Prod.ext rfl (Equiv.ext fun i ↦ ?_)
    have h1 := (mem_alcove_iff.mp hx₁).2 (σ₁ i); have h2 := (mem_alcove_iff.mp hx₁).2 (σ₂ i)
    exact (mem_alcove_iff.mp hx₁).1.injective (circleRoot_inj_Ico hm
      ⟨le_of_lt h1.1, h1.2⟩ ⟨le_of_lt h2.1, h2.2⟩
      (by simpa [Function.comp_apply, alcoveSubTupleC_apply] using congrFun heq i))
  symm; refine Finset.prod_bij (fun p _ ↦ alcoveSubTupleC m p.1 ∘ p.2) hmem hinj (fun u hu ↦ ?_)
    fun p hp ↦ (hFG p.1 (Finset.mem_product.mp hp).1 p.2).symm
  rw [Finset.mem_filter, mem_muMTuples_iff hm] at hu
  obtain ⟨x, ⟨hx, σ, hux⟩, _⟩ := (master_nondegenerate hN hm hu.1 hu.2).1
  exact ⟨⟨x, σ⟩, Finset.mem_product.mpr ⟨hx, Finset.mem_univ _⟩, hux.symm⟩

/-- The number of non-degenerate tuples in $\mu_m^{N-1}$ equals $(N-1)! M_N(m)$ (`cor:count`,
`rem:counts`). -/
theorem card_muMTuples_injective {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) :
    ((muMTuples m N).filter fun u ↦ Function.Injective (oneConsFin u)).card =
      (N - 1).factorial * alcoveCard N m := by
  classical
  have hsum := prod_alcovePerm (B := Multiplicative ℕ) hN hm (fun _ ↦ Multiplicative.ofAdd 1)
    (fun _ ↦ Multiplicative.ofAdd 1) (fun _ _ _ ↦ rfl)
  simp only [Finset.prod_const, ← ofAdd_nsmul, smul_eq_mul, mul_one] at hsum
  simpa [Finset.card_product, Fintype.card_perm, card_alcove hm, mul_comm] using
    Multiplicative.ofAdd.injective hsum

/-- Inequality $(N-1)! M_N(m) \le m^{N-1}$ for $1 \le N$ and $1 \le m$. -/
theorem factorial_mul_alcoveCard_le {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) :
    (N - 1).factorial * alcoveCard N m ≤ m ^ (N - 1) := by
  rw [← card_muMTuples_injective hN hm, ← card_muMTuples hm]; exact Finset.card_filter_le _ _

/-- The number of degenerate tuples in $\mu_m^{N-1}$ equals $m^{N-1} - (N-1)! M_N(m)$
(`cor:count`). -/
theorem card_muMTuples_not_injective {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) :
    ((muMTuples m N).filter fun u ↦ ¬ Function.Injective (oneConsFin u)).card =
      m ^ (N - 1) - (N - 1).factorial * alcoveCard N m := by
  classical
  have hsum := Finset.card_filter_add_card_filter_not (s := muMTuples m N)
    (fun u ↦ Function.Injective (oneConsFin u))
  rw [card_muMTuples_injective hN hm, card_muMTuples hm] at hsum; omega

/-- Birthday proportion formula (`rem:rel_size`): for $1 \le N$ and $1 \le m$,
$\frac{(N-1)! M_N(m)}{m^{N-1}} = \prod_{k=1}^{N-1} (1 - k/m)$. -/
theorem birthday_ratio_eq_prod {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) :
    (((N - 1).factorial * alcoveCard N m : ℕ) : ℝ) / ((m : ℝ) ^ (N - 1)) =
      ∏ k ∈ Finset.Icc 1 (N - 1), (1 - (k : ℝ) / (m : ℝ)) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdesc (n : ℕ) : (((m - 1).descFactorial n : ℕ) : ℝ) =
      ∏ k ∈ Finset.Icc 1 n, ((m : ℝ) - (k : ℝ)) := by
    induction n with
    | zero => simp
    | succ r ih =>
      have hIcc : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) :=
        Finset.ext fun k ↦ by simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.prod_insert (by simp), mul_comm, ← ih]
      by_cases hrm : r + 1 ≤ m
      · rw [Nat.descFactorial_succ, show m - 1 - r = m - (r + 1) from by omega, Nat.cast_mul,
          Nat.cast_sub hrm]; push_cast; ring
      · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : m - 1 < r + 1), Nat.cast_zero]
        by_cases hmr : m ≤ r
        · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]; simp
        · rw [show m = r + 1 from by omega]; simp
  have hnum : (((N - 1).factorial * alcoveCard N m : ℕ) : ℝ) =
      ∏ k ∈ Finset.Icc 1 (N - 1), ((m : ℝ) - (k : ℝ)) := by
    rw [alcoveCard_def, ← Nat.descFactorial_eq_factorial_mul_choose]; exact hdesc (N - 1)
  have hpow : (m : ℝ) ^ (N - 1) = ∏ _k ∈ Finset.Icc 1 (N - 1), (m : ℝ) := by
    rw [Finset.prod_const, Nat.card_Icc]; simp [show 1 ≤ N from hN]
  rw [hnum, hpow, ← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun k _ ↦ by field_simp [hm0]

end UnitCircleAndMaster

/-! ### Section 3.2: The resultant decomposition formula and root extraction -/

section ResultantFormula

private lemma prod_muM_eq_neg_one_pow {m : ℕ} (hm : 1 ≤ m) :
    ∏ z ∈ muM m, z = (-1 : ℂ) ^ (m - 1) := by
  have heval := congrArg (Polynomial.eval (0 : ℂ)) (unitPolyQ_eq_prod_muM hm)
  simp only [unitPolyQ_def, Polynomial.eval_sub, Polynomial.eval_X_pow,
    zero_pow (by omega : m ≠ 0), Polynomial.eval_one, zero_sub, Polynomial.eval_prod,
    Polynomial.eval_X, Polynomial.eval_C] at heval
  rw [Finset.prod_congr rfl (fun z _ ↦ show -z = (-1 : ℂ) * z by ring),
    Finset.prod_mul_distrib, Finset.prod_const, card_muM hm] at heval
  have hsq : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by
    rw [← pow_two, ← pow_mul, mul_comm, pow_mul]; simp
  have hpar : (-1 : ℂ) ^ (m + 1) = (-1 : ℂ) ^ (m - 1) := by
    rw [show m + 1 = (m - 1) + 2 from by omega, pow_add]; simp
  calc ∏ z ∈ muM m, z = (-1 : ℂ) ^ m * ((-1 : ℂ) ^ m * ∏ z ∈ muM m, z) := by
        rw [← mul_assoc, hsq, one_mul]
    _ = (-1 : ℂ) ^ (m - 1) := by rw [← heval, ← pow_succ, hpar]

private lemma prod_muMTuples_coord_pow {N m : ℕ} (hm : 1 ≤ m) :
    (∏ u ∈ muMTuples m N, ∏ i : Fin (N - 1), u i ^ (N - 1)) = (resultantSign N m : ℂ) := by
  by_cases hN2 : N ≤ 1
  · simp [show N - 1 = 0 from by omega, resultantSign, show N ≠ 2 from by omega]
  · have hN : 2 ≤ N := by omega
    have hcoord (i : Fin (N - 1)) :
        ∏ u ∈ muMTuples m N, u i = (∏ z ∈ muM m, z) ^ (m ^ (N - 2)) := by
      rw [← Finset.prod_fiberwise_of_maps_to (s := muMTuples m N) (t := muM m) (g := fun u ↦ u i)
        (fun u hu ↦ by rw [muMTuples_def, Fintype.mem_piFinset] at hu; exact hu i) (fun u ↦ u i),
        ← Finset.prod_pow (muM m) (m ^ (N - 2)) (fun z : ℂ ↦ z)]
      refine Finset.prod_congr rfl fun z hz ↦ ?_
      rw [Finset.prod_congr rfl fun u hu ↦ (Finset.mem_filter.mp hu).2, Finset.prod_const,
        muMTuples_def, ← Fintype.piFinset_update_singleton_eq_filter_piFinset_eq
          (fun _ : Fin (N - 1) ↦ muM m) i hz,
        Fintype.card_piFinset, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [Function.update_self, Finset.card_singleton, one_mul]
      rw [Finset.prod_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj), card_muM hm], Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin,
        show N - 1 - 1 = N - 2 from by omega]
    rw [Finset.prod_comm]
    simp_rw [Finset.prod_pow (muMTuples m N) (N - 1), hcoord, prod_muM_eq_neg_one_pow hm,
      Finset.prod_const, Finset.card_fin]
    by_cases hN_eq2 : N = 2
    · subst hN_eq2; simp [resultantSign_two]
    · have hN3 : 3 ≤ N := by omega
      rw [resultantSign_of_three_le hN3, Int.cast_one, ← pow_mul, ← pow_mul, ← pow_mul]
      have hev : Even ((m - 1) * (m ^ (N - 2) * ((N - 1) * (N - 1)))) := by
        rcases Nat.even_or_odd m with hm_ev | ⟨k, hk⟩
        · have hev : Even (m ^ (N - 2)) := by
            rw [show N - 2 = (N - 3) + 1 from by omega, pow_succ']; exact hm_ev.mul_right _
          exact (hev.mul_right _).mul_left _
        · have hm1 : Even (m - 1) := ⟨k, by omega⟩; exact hm1.mul_right _
      obtain ⟨t, ht⟩ := hev; rw [ht, ← two_mul, pow_mul]; simp

/-- The resultant decomposition theorem (`thm:resultant`, `eq:resultant_decomposition`) over `ℂ`.
-/
theorem widetildeD_eq_complex {N m : ℕ} (hN : 2 ≤ N) (hm : 1 ≤ m) :
    widetildeD m N ℂ =
      C (resultantSign N m : ℂ) *
        X ^ (m ^ (N - 1) - alcoveCard N m * (N - 1).factorial) *
        (verlindePoly m N).map (algebraMap ℝ ℂ) ^ (N - 1).factorial := by
  classical
  have hQ_monic : ∀ _i : Fin (N - 1), (unitPolyQ m ℂ).Monic := fun _ ↦
    Polynomial.monic_X_pow_sub_one (by omega : m ≠ 0)
  have hsplit : ∀ _i : Fin (N - 1), (unitPolyQ m ℂ).map (Polynomial.C : ℂ →+* ℂ[X]) =
      ∏ z ∈ (muM m).image Polynomial.C, (X - C z) := fun _i ↦ by
    rw [Finset.prod_image (fun _ _ _ _ hab ↦ Polynomial.C_injective hab)]
    have hq := congrArg (Polynomial.map Polynomial.C) (unitPolyQ_eq_prod_muM hm)
    rw [Polynomial.map_prod] at hq; convert hq using 2 with z; simp
  have hmap := map_iteratedResultant_eq_prod_piFinset (Polynomial.C : ℂ →+* ℂ[X])
    (RingHom.id ℂ[X]) (fun _ ↦ rfl) (fun _ : Fin (N - 1) ↦ unitPolyQ m ℂ) hQ_monic
    (fun _ ↦ (muM m).image Polynomial.C) hsplit (auxPolyW N ℂ)
  rw [RingHom.id_apply, ← widetildeD_def] at hmap
  have hprod_eval :
      (∏ u ∈ Fintype.piFinset fun _ : Fin (N - 1) ↦ (muM m).image Polynomial.C,
          MvPolynomial.eval₂ (RingHom.id ℂ[X]) u (auxPolyW N ℂ)) =
        ∏ u ∈ muMTuples m N, (C (∏ i : Fin (N - 1), u i ^ (N - 1)) * X -
          C ((-1 : ℂ) ^ N.choose 2 * vandermondeProd (oneConsFin u) ^ 2)) := by
    refine prod_piFinset_C_image (fun _ : Fin (N - 1) ↦ muM m) _ _
      fun u _ ↦ Polynomial.funext fun w ↦ ?_
    rw [MvPolynomial.eval₂_id, evalAuxPolyW_eq_eval, evalAuxPolyW_def]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    ring
  rw [hmap, hprod_eval, ← Finset.prod_filter_mul_prod_filter_not (muMTuples m N)
    (fun u ↦ Function.Injective (oneConsFin u))]
  let nonDeg := (muMTuples m N).filter fun u ↦ Function.Injective (oneConsFin u)
  let deg := (muMTuples m N).filter fun u ↦ ¬ Function.Injective (oneConsFin u)
  have hnonDeg : (∏ u ∈ nonDeg, (C (∏ i : Fin (N - 1), u i ^ (N - 1)) * X -
      C ((-1 : ℂ) ^ N.choose 2 * vandermondeProd (oneConsFin u) ^ 2))) =
      (∏ u ∈ nonDeg, C (∏ i : Fin (N - 1), u i ^ (N - 1))) *
        (verlindePoly m N).map (algebraMap ℝ ℂ) ^ (N - 1).factorial := by
    let P : (Fin (N - 1) → ℤ) × Equiv.Perm (Fin (N - 1)) → ℂ[X] := fun p ↦
      C (∏ i : Fin (N - 1), (alcoveSubTupleC m p.1 ∘ p.2) i ^ (N - 1)) *
        (X - C (alcoveRoot m p.1 : ℂ))
    have hbij : (∏ u ∈ nonDeg, (C (∏ i : Fin (N - 1), u i ^ (N - 1)) * X -
        C ((-1 : ℂ) ^ N.choose 2 * vandermondeProd (oneConsFin u) ^ 2))) =
        ∏ p ∈ alcove m N ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin (N - 1)))), P p := by
      refine prod_alcovePerm (by omega) hm _ P fun x hx σ ↦ Polynomial.funext fun w ↦ ?_
      have hlin := ((master_nondegenerate (by omega) hm (fun i ↦ by
        simpa [alcoveSubTupleC_apply] using circleRoot_pow_eq_one (by omega) (x (σ i)))
        (by rw [oneConsFin_comp_perm (by omega)]
            exact (alcoveSubTupleC_inj_ext (by omega) hm hx).comp
              (permLift (by omega) σ).injective)).2 x hx σ rfl).1 w
      rw [evalAuxPolyW_def] at hlin
      simp only [P, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
        Polynomial.eval_X]; rw [← hlin]; ring
    rw [hbij]; dsimp [P]; rw [Finset.prod_mul_distrib]; congr 1
    · exact (prod_alcovePerm (by omega) hm _ _ fun _ _ _ ↦ rfl).symm
    · rw [Finset.prod_product, verlindePoly_def, Polynomial.map_prod]
      simp_rw [Finset.prod_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
      rw [Finset.prod_pow]; exact congrArg (· ^ _) (Finset.prod_congr rfl fun x _ ↦ by simp)
  have hdeg : (∏ u ∈ deg, (C (∏ i : Fin (N - 1), u i ^ (N - 1)) * X -
      C ((-1 : ℂ) ^ N.choose 2 * vandermondeProd (oneConsFin u) ^ 2))) =
      (∏ u ∈ deg, C (∏ i : Fin (N - 1), u i ^ (N - 1))) *
        X ^ (m ^ (N - 1) - alcoveCard N m * (N - 1).factorial) := by
    have hsplit_deg : (∏ u ∈ deg, (C (∏ i : Fin (N - 1), u i ^ (N - 1)) * X -
        C ((-1 : ℂ) ^ N.choose 2 * vandermondeProd (oneConsFin u) ^ 2))) =
        ∏ u ∈ deg, (C (∏ i : Fin (N - 1), u i ^ (N - 1)) * X) :=
      Finset.prod_congr rfl fun u hu ↦ Polynomial.funext fun w ↦ by
        have hw := (master_degenerate hm ((mem_muMTuples_iff hm).mp (Finset.mem_filter.mp hu).1)
          (Finset.mem_filter.mp hu).2).1 w
        rw [evalAuxPolyW_def] at hw; simpa [mul_comm] using hw
    rw [hsplit_deg, Finset.prod_mul_distrib, Finset.prod_const,
      card_muMTuples_not_injective (by omega) hm, mul_comm (alcoveCard N m)]
  change (∏ u ∈ nonDeg, _) * (∏ u ∈ deg, _) = _
  have hlead_prod : (∏ u ∈ nonDeg, C (∏ i : Fin (N - 1), u i ^ (N - 1))) *
      (∏ u ∈ deg, C (∏ i : Fin (N - 1), u i ^ (N - 1))) = C (resultantSign N m : ℂ) := by
    rw [Finset.prod_filter_mul_prod_filter_not (muMTuples m N)
      (fun u ↦ Function.Injective (oneConsFin u))
      (fun u ↦ C (∏ i : Fin (N - 1), u i ^ (N - 1))),
      ← map_prod Polynomial.C, prod_muMTuples_coord_pow hm]
  rw [hnonDeg, hdeg]; linear_combination
    X ^ (m ^ (N - 1) - alcoveCard N m * (N - 1).factorial) *
      (verlindePoly m N).map (algebraMap ℝ ℂ) ^ (N - 1).factorial * hlead_prod

/-- Mapping `widetildeD m N ℤ` to any commutative ring `R` yields `widetildeD m N R`. -/
theorem widetildeD_map_intCast {m N : ℕ} (hm : 1 ≤ m) (R : Type*) [CommRing R] :
    (widetildeD m N ℤ).map (Int.castRingHom R) = widetildeD m N R := by
  have hQ_monic : ∀ _i : Fin (N - 1), (unitPolyQ m ℤ).Monic := fun _ ↦
    Polynomial.monic_X_pow_sub_one (by omega : m ≠ 0)
  let ψ := Int.castRingHom R; let φ := Polynomial.mapRingHom ψ
  have hmap := map_iteratedResultant ψ φ (fun r ↦ by simp [φ, ψ, Polynomial.algebraMap_eq])
    (fun _ : Fin (N - 1) ↦ unitPolyQ m ℤ) hQ_monic (auxPolyW N ℤ)
  have hmapQ : (fun _ : Fin (N - 1) ↦ (unitPolyQ m ℤ).map ψ) = fun _ ↦ unitPolyQ m R :=
    funext fun _ ↦ by simp [unitPolyQ_def]
  have hmapW : MvPolynomial.map φ (auxPolyW N ℤ) = auxPolyW N R := by
    rw [auxPolyW_def, auxPolyW_def, map_sub, map_mul, map_mul, map_pow, map_pow, map_neg,
      map_one, MvPolynomial.map_C, map_prod, show φ Polynomial.X = Polynomial.X from by simp [φ],
      map_vandermondeProd (MvPolynomial.map φ),
      oneConsFin_map_apply (MvPolynomial.map φ) (map_one _),
      show (fun i : Fin (N - 1) ↦ (MvPolynomial.map φ) (MvPolynomial.X i)) =
        fun i : Fin (N - 1) ↦ MvPolynomial.X i from funext fun i ↦ by simp]
    congr 2; exact Finset.prod_congr rfl fun i _ ↦ by simp
  rw [widetildeD_def, widetildeD_def, ← hmapQ, ← hmapW]; exact hmap

/-- The resultant decomposition theorem (`thm:resultant`, `eq:resultant_decomposition`) over `ℝ`.
-/
theorem widetildeD_eq {N m : ℕ} (hN : 2 ≤ N) (hm : 1 ≤ m) :
    widetildeD m N ℝ =
      C (resultantSign N m : ℝ) *
        X ^ (m ^ (N - 1) - alcoveCard N m * (N - 1).factorial) *
        verlindePoly m N ^ (N - 1).factorial := by
  apply Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
  have hleft : (widetildeD m N ℝ).map (algebraMap ℝ ℂ) = widetildeD m N ℂ := by
    rw [← widetildeD_map_intCast hm ℝ, ← widetildeD_map_intCast hm ℂ, Polynomial.map_map]
    exact congrArg (fun h ↦ Polynomial.map h (widetildeD m N ℤ)) (RingHom.ext fun n ↦ by simp)
  rw [hleft, widetildeD_eq_complex hN hm]
  simp [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]

/-- Root-extraction identity (`cor:extract`) over `ℝ` for $N \ge 3$, $m \ge 1$, and $w \ne 0$. -/
theorem verlindePoly_pow_extract {N m : ℕ} (hN : 3 ≤ N) (hm : 1 ≤ m) {w : ℝ} (hw : w ≠ 0) :
    (verlindePoly m N).eval w ^ (N - 1).factorial =
      1 / w ^ (m ^ (N - 1) - alcoveCard N m * (N - 1).factorial) * (widetildeD m N ℝ).eval w := by
  rw [widetildeD_eq (by omega) hm]; simp [resultantSign_of_three_le hN, pow_ne_zero _ hw]

/-- Root-extraction identity (`cor:extract`) over `ℂ` for $N \ge 3$, $m \ge 1$, and $w \ne 0$. -/
theorem verlindePoly_pow_extract_complex {N m : ℕ} (hN : 3 ≤ N) (hm : 1 ≤ m) {w : ℂ}
    (hw : w ≠ 0) :
    ((verlindePoly m N).map (algebraMap ℝ ℂ)).eval w ^ (N - 1).factorial =
      1 / w ^ (m ^ (N - 1) - alcoveCard N m * (N - 1).factorial) * (widetildeD m N ℂ).eval w := by
  rw [widetildeD_eq_complex (by omega) hm]; simp [resultantSign_of_three_le hN, pow_ne_zero _ hw]

end ResultantFormula

end Papers.arxiv_2609_36088
