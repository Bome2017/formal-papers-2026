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

public import Papers.arxiv_2608_18139.FaaDiBruno
public import Papers.arxiv_2608_18139.MainTheorem
public import Papers.arxiv_2608_18139.SymmetricSnDualVanishing

import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The Total Diagonal of $G(r, n)$ and Raw vs. Transferred Derivatives of $U_k$

This module formalizes Section 7 (`\label{sec:diagonale}`) of `arXiv:2608.18139` under standard Lean
axioms: the preimage $\mathcal{T} = \{x \in \mathbb{C}^n : x_1^r = \cdots = x_n^r\}$ of the total
diagonal, its $G(r, n)$-stability, its decomposition into $r^{n-1}$ lines meeting solely at the
origin with transitive $G(r, n)$-action, the vanishing and algebraic characterization of $U_k$ along
$\mathcal{T}$, the vanishing of $\Delta$-derivatives on $\mathcal{T} \cap \Omega$, the raw pure
derivatives $\partial_{x_i}^d U_k$ on $\mathcal{T}$ across all order regimes (with $r = 1$
consistency), and the mixed raw derivatives on $\mathcal{T}$.

## Main declarations

- `totalDiagonal`, `totalDiagLine`, `isGrnStable_totalDiagonal`,
  `totalDiagonal_eq_iUnion_totalDiagLine`, `card_totalDiagLine_index`,
  `fintypeCard_totalDiagLine_index`, `totalDiagLine_inter_eq_singleton_zero`,
  `totalDiagLine_injective`, `card_range_totalDiagLine`, `grn_transitive_totalDiagLine`:
  geometric structure of $\mathcal{T}$.
- `cor_diag_eval_grnDualCoord_of_mem_totalDiagonal`,
  `cor_diag_eval_grnDualCoord_of_mem_totalDiagLine`, `cor_diag_totalDiagonal_iff`: evaluation and
  characterization of $\mathcal{T}$ by $U_2 = \dots = U_n = 0$.
- `deltaSeq`, `deltaSeq_transfer`, `prop_thm16delta_deltaSeq_grnDualCoord_totalDiagonal`:
  iterated $\Delta$-derivatives and vanishing on $\mathcal{T} \cap \Omega$.
- `gammaConst`, `thm_16brut_eval`, `thm_16brut_lt`, `thm_16brut_eq`,
  `thm_16brut_eq_zero_at_zero`, `thm_16brut_eq_ne_zero`, `thm_16brut_eq_r_one`,
  `thm_16brut_gt_lt`, `thm_16brut_gt_eq`, `thm_16brut_gt_gt`, `thm_16brut`:
  raw pure derivatives $\partial_{x_i}^d U_k$ on $\mathcal{T}$.
- `mixedOpSeq`, `mixedOp_eq_iterPartialDeriv_concat`, `cor_mixed_U_k`,
  `cor_mixed_U_k_eq_zero_of_sum_lt`: mixed raw derivatives on $\mathcal{T}$.

## Source correspondence

- `manuscript.tex` (`arXiv:2608.18139`, Section 7):
  - Section 7.1 (`\label{prop:structT}`): `totalDiagonal`, `totalDiagLine`,
    `isGrnStable_totalDiagonal`, `totalDiagonal_eq_iUnion_totalDiagLine`,
    `card_totalDiagLine_index`, `totalDiagLine_inter_eq_singleton_zero`,
    `totalDiagLine_injective`, `grn_transitive_totalDiagLine`.
  - Section 7.2 (`\label{cor:diag}`): `cor_diag_eval_grnDualCoord_of_mem_totalDiagonal`,
    `cor_diag_totalDiagonal_iff`.
  - Section 7.3 (`\label{prop:thm16delta}`): `deltaSeq`, `deltaSeq_transfer`,
    `prop_thm16delta_deltaSeq_grnDualCoord_totalDiagonal`.
  - Section 7.4 (`\label{thm:16brut}`): `gammaConst`, `thm_16brut_lt`, `thm_16brut_eq`,
    `thm_16brut_gt_lt`, `thm_16brut_gt_eq`, `thm_16brut_gt_gt`, `thm_16brut`, and
    `thm_16brut_eq_r_one`.
  - Section 7.4 (`\label{cor:mixed-U_k}`): `mixedOp_eq_iterPartialDeriv_concat`, `cor_mixed_U_k`,
    `cor_mixed_U_k_eq_zero_of_sum_lt`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_18139

section TotalDiagonalGeometry

private lemma rootsOfUnity_val_pow {r : ℕ} (ζ : rootsOfUnity r ℂ) :
    ((ζ : ℂˣ) : ℂ) ^ r = 1 := by
  rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity r (ζ : ℂˣ)).mp ζ.2, Units.val_one]

/-- The preimage $\mathcal{T} := \{x \in \mathbb{C}^n : x_1^r = x_2^r = \cdots = x_n^r\}$ of the
total diagonal under $x \mapsto x^r$. -/
def totalDiagonal (n r : ℕ) : Set (Fin n → ℂ) :=
  {x | ∀ i j : Fin n, x i ^ r = x j ^ r}

theorem totalDiagonal_def (n r : ℕ) :
    totalDiagonal n r = {x : Fin n → ℂ | ∀ i j : Fin n, x i ^ r = x j ^ r} := rfl

@[simp]
theorem mem_totalDiagonal_iff {n r : ℕ} {x : Fin n → ℂ} :
    x ∈ totalDiagonal n r ↔ ∀ i j : Fin n, x i ^ r = x j ^ r := Iff.rfl

theorem mem_totalDiagonal_iff_powVec {n r : ℕ} {x : Fin n → ℂ} :
    x ∈ totalDiagonal n r ↔ ∀ i j : Fin n, powVec r x i = powVec r x j := by
  simp only [mem_totalDiagonal_iff, powVec_apply]

theorem zero_mem_totalDiagonal (n r : ℕ) : (0 : Fin n → ℂ) ∈ totalDiagonal n r := by
  intro _ _; simp

/-- Complex line $L_\zeta := \{(a, \zeta_2 a, \dots, \zeta_n a) : a \in \mathbb{C}\}$ indexed by
$\zeta \in \mu_r^{n-1}$. -/
def totalDiagLine {n r : ℕ} (hn : 1 ≤ n)
    (ζ : {i : Fin n // i ≠ ⟨0, hn⟩} → rootsOfUnity r ℂ) : Set (Fin n → ℂ) :=
  Set.range fun a : ℂ ↦ fun i ↦
    (if h : i = ⟨0, hn⟩ then 1 else ((ζ ⟨i, h⟩ : ℂˣ) : ℂ)) * a

theorem totalDiagLine_def {n r : ℕ} (hn : 1 ≤ n)
    (ζ : {i : Fin n // i ≠ ⟨0, hn⟩} → rootsOfUnity r ℂ) :
    totalDiagLine hn ζ = Set.range fun a : ℂ ↦ fun i ↦
      (if h : i = ⟨0, hn⟩ then 1 else ((ζ ⟨i, h⟩ : ℂˣ) : ℂ)) * a := rfl

theorem mem_totalDiagLine_iff {n r : ℕ} (hn : 1 ≤ n)
    (ζ : {i : Fin n // i ≠ ⟨0, hn⟩} → rootsOfUnity r ℂ) {x : Fin n → ℂ} :
    x ∈ totalDiagLine hn ζ ↔
      ∃ a : ℂ, ∀ i : Fin n, x i = (if h : i = ⟨0, hn⟩ then 1 else ((ζ ⟨i, h⟩ : ℂˣ) : ℂ)) * a := by
  rw [totalDiagLine_def, Set.mem_range]
  refine ⟨fun ⟨a, ha⟩ ↦ ⟨a, fun i ↦ (congrFun ha i).symm⟩, fun ⟨a, ha⟩ ↦ ⟨a, funext fun i ↦ ?_⟩⟩
  exact (ha i).symm

theorem zero_mem_totalDiagLine {n r : ℕ} (hn : 1 ≤ n)
    (ζ : {i : Fin n // i ≠ ⟨0, hn⟩} → rootsOfUnity r ℂ) :
    (0 : Fin n → ℂ) ∈ totalDiagLine hn ζ :=
  (mem_totalDiagLine_iff hn ζ).mpr ⟨0, fun _ ↦ by simp⟩

theorem totalDiagLine_subset_totalDiagonal {n r : ℕ} (hn : 1 ≤ n)
    (ζ : {i : Fin n // i ≠ ⟨0, hn⟩} → rootsOfUnity r ℂ) :
    totalDiagLine hn ζ ⊆ totalDiagonal n r := by
  intro x hx
  rcases (mem_totalDiagLine_iff hn ζ).mp hx with ⟨a, ha⟩
  have hpow : ∀ i : Fin n, x i ^ r = a ^ r := fun i ↦ by
    rw [ha i, mul_pow]
    by_cases hi : i = ⟨0, hn⟩
    · simp [hi]
    · simp [hi, rootsOfUnity_val_pow]
  intro i j
  rw [hpow i, hpow j]

/-- The total diagonal preimage $\mathcal{T}$ is $G(r, n)$-stable. -/
theorem isGrnStable_totalDiagonal (n r : ℕ) : IsGrnStable (totalDiagonal n r) r := by
  intro g hg x hx
  rcases mem_grnGroup_iff.mp hg with ⟨u, σ, rfl⟩
  intro i j
  simp only [ComplexReflectionGroup.monomialLinearEquiv_apply, mul_pow,
    rootsOfUnity_val_pow, one_mul]
  exact hx (σ⁻¹ i) (σ⁻¹ j)

/-- Decomposition of $\mathcal{T}$: for $n \ge 1$ and $r \ge 1$,
$\mathcal{T} = \bigcup_{\zeta \in \mu_r^{n-1}} L_\zeta$. -/
theorem totalDiagonal_eq_iUnion_totalDiagLine {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) :
    totalDiagonal n r =
      ⋃ ζ : {i : Fin n // i ≠ ⟨0, hn⟩} → rootsOfUnity r ℂ, totalDiagLine hn ζ := by
  refine le_antisymm ?_ (Set.iUnion_subset fun ζ ↦ totalDiagLine_subset_totalDiagonal hn ζ)
  intro x hx
  by_cases hx0 : x ⟨0, hn⟩ = 0
  · have hzero : x = 0 := funext fun i ↦ by
      have hpow0 : x i ^ r = 0 := by
        rw [hx i ⟨0, hn⟩, hx0, zero_pow (by omega)]
      exact eq_zero_of_pow_eq_zero hpow0
    rw [hzero]
    exact Set.mem_iUnion.mpr ⟨fun _ ↦ 1, zero_mem_totalDiagLine hn (fun _ ↦ 1)⟩
  · have hxi_ne : ∀ i : Fin n, x i ≠ 0 := fun i hi0 ↦ by
      have hpow0 : x ⟨0, hn⟩ ^ r = 0 := by
        rw [hx ⟨0, hn⟩ i, hi0, zero_pow (by omega)]
      exact hx0 (eq_zero_of_pow_eq_zero hpow0)
    let ζ : {i : Fin n // i ≠ ⟨0, hn⟩} → rootsOfUnity r ℂ := fun ⟨i, _⟩ ↦
      ⟨Units.mk0 (x i / x ⟨0, hn⟩) (div_ne_zero (hxi_ne i) hx0),
        (mem_rootsOfUnity r _).mpr <| Units.ext <| by
          rw [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one, div_pow, hx i ⟨0, hn⟩,
            div_self (pow_ne_zero r hx0)]⟩
    refine Set.mem_iUnion.mpr ⟨ζ, (mem_totalDiagLine_iff hn ζ).mpr ⟨x ⟨0, hn⟩, fun i ↦ ?_⟩⟩
    by_cases hi : i = ⟨0, hn⟩
    · simp [hi]
    · simp only [hi, ↓reduceDIte, ζ, Units.val_mk0]
      exact (div_mul_cancel₀ (x i) hx0).symm

/-- Line count for $\mathcal{T}$: for $n \ge 1$ and $r \ge 1$, the index set $\mu_r^{n-1}$ of lines
has cardinality $r^{n-1}$. -/
theorem card_totalDiagLine_index {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) :
    Nat.card ({i : Fin n // i ≠ ⟨0, hn⟩} → rootsOfUnity r ℂ) = r ^ (n - 1) := by
  classical
  have : NeZero r := ⟨by omega⟩
  have : Fintype (rootsOfUnity r ℂ) := Fintype.ofFinite _
  have hsub : Fintype.card {i : Fin n // i ≠ ⟨0, hn⟩} = n - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    congr 1
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, ← Nat.card_eq_fintype_card,
    Complex.card_rootsOfUnity r, hsub]

/-- `Fintype.card` version of `card_totalDiagLine_index`. -/
theorem fintypeCard_totalDiagLine_index {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    [Fintype ({i : Fin n // i ≠ ⟨0, hn⟩} → rootsOfUnity r ℂ)] :
    Fintype.card ({i : Fin n // i ≠ ⟨0, hn⟩} → rootsOfUnity r ℂ) = r ^ (n - 1) := by
  rw [← Nat.card_eq_fintype_card, card_totalDiagLine_index hn hr]

/-- Intersection of diagonal lines at the origin: distinct lines $L_\zeta$ and $L_{\zeta'}$
intersect exclusively at $\{0\}$. -/
theorem totalDiagLine_inter_eq_singleton_zero {n r : ℕ} (hn : 1 ≤ n)
    {ζ₁ ζ₂ : {i : Fin n // i ≠ ⟨0, hn⟩} → rootsOfUnity r ℂ} (hne : ζ₁ ≠ ζ₂) :
    totalDiagLine hn ζ₁ ∩ totalDiagLine hn ζ₂ = {0} := by
  refine le_antisymm ?_
    (Set.singleton_subset_iff.mpr ⟨zero_mem_totalDiagLine hn ζ₁, zero_mem_totalDiagLine hn ζ₂⟩)
  intro x hx
  rcases (mem_totalDiagLine_iff hn ζ₁).mp hx.1 with ⟨a₁, ha₁⟩
  rcases (mem_totalDiagLine_iff hn ζ₂).mp hx.2 with ⟨a₂, ha₂⟩
  have ha0 : a₁ = a₂ := by
    have h1 := ha₁ ⟨0, hn⟩
    have h2 := ha₂ ⟨0, hn⟩
    simp only [↓reduceDIte, one_mul] at h1 h2
    exact h1.symm.trans h2
  subst ha0
  by_cases ha : a₁ = 0
  · subst ha
    rw [Set.mem_singleton_iff]
    ext i
    simp [ha₁ i]
  · exfalso
    apply hne
    ext ⟨i, hi⟩ : 2
    have h1 := ha₁ i
    have h2 := ha₂ i
    simp only [hi, ↓reduceDIte] at h1 h2
    have hval := mul_right_cancel₀ ha (h1.symm.trans h2)
    exact Units.ext hval

/-- Distinct lines $L_\zeta \setminus \{0\}$ are pairwise disjoint away from the origin. -/
theorem totalDiagLine_disjoint_compl_zero {n r : ℕ} (hn : 1 ≤ n)
    {ζ₁ ζ₂ : {i : Fin n // i ≠ ⟨0, hn⟩} → rootsOfUnity r ℂ} (hne : ζ₁ ≠ ζ₂) :
    Disjoint (totalDiagLine hn ζ₁ \ {0}) (totalDiagLine hn ζ₂ \ {0}) := by
  rw [Set.disjoint_iff]
  intro x ⟨hx₁, hx₂⟩
  have hinter : x ∈ totalDiagLine hn ζ₁ ∩ totalDiagLine hn ζ₂ := ⟨hx₁.1, hx₂.1⟩
  rw [totalDiagLine_inter_eq_singleton_zero hn hne] at hinter
  exact hx₁.2 hinter

/-- The map $\zeta \mapsto L_\zeta$ from $\mu_r^{n-1}$ to lines in $\mathbb{C}^n$ is injective. -/
theorem totalDiagLine_injective {n r : ℕ} (hn : 1 ≤ n) :
    Function.Injective (totalDiagLine hn (r := r)) := by
  intro ζ₁ ζ₂ heq
  by_contra hne
  have h1 : (fun i ↦ if h : i = ⟨0, hn⟩ then (1 : ℂ) else ((ζ₁ ⟨i, h⟩ : ℂˣ) : ℂ)) ∈
      totalDiagLine hn ζ₁ :=
    (mem_totalDiagLine_iff hn ζ₁).mpr ⟨1, fun _ ↦ by rw [mul_one]⟩
  have h12 : (fun i ↦ if h : i = ⟨0, hn⟩ then (1 : ℂ) else ((ζ₁ ⟨i, h⟩ : ℂˣ) : ℂ)) ∈
      totalDiagLine hn ζ₁ ∩ totalDiagLine hn ζ₂ :=
    ⟨h1, heq ▸ h1⟩
  rw [totalDiagLine_inter_eq_singleton_zero hn hne, Set.mem_singleton_iff] at h12
  have h0 := congrFun h12 ⟨0, hn⟩
  simp at h0

/-- For $n \ge 1$ and $r \ge 1$, the set of lines $\{L_\zeta : \zeta \in \mu_r^{n-1}\}$ has exact
cardinality $r^{n-1}$. -/
theorem card_range_totalDiagLine {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) :
    Nat.card (Set.range (totalDiagLine hn (r := r))) = r ^ (n - 1) := by
  rw [← Nat.card_congr (Equiv.ofInjective _ (totalDiagLine_injective hn)),
    card_totalDiagLine_index hn hr]

/-- Transitivity on diagonal lines: $G(r, n)$ acts transitively on the lines
$\{L_\zeta\}_{\zeta \in \mu_r^{n-1}}$ via the diagonal element $(\eta_1, \dots, \eta_n;
\mathrm{id})$ with $\eta_1 = 1$ and $\eta_i = \zeta'_i / \zeta_i$. -/
theorem grn_transitive_totalDiagLine {n r : ℕ} (hn : 1 ≤ n)
    (ζ₁ ζ₂ : {i : Fin n // i ≠ ⟨0, hn⟩} → rootsOfUnity r ℂ) :
    ∃ g ∈ grnGroup n r, g '' totalDiagLine hn ζ₁ = totalDiagLine hn ζ₂ := by
  let η : Fin n → rootsOfUnity r ℂ := fun i ↦
    if h : i = ⟨0, hn⟩ then 1 else ζ₂ ⟨i, h⟩ / ζ₁ ⟨i, h⟩
  let g : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) :=
    ComplexReflectionGroup.diagLinearEquiv (fun i ↦ (η i : ℂˣ))
  refine ⟨g, mem_grnGroup_iff.mpr ⟨η, 1, (ComplexReflectionGroup.diagLinearEquiv_def _).symm⟩, ?_⟩
  ext y
  refine ⟨?_, fun hy ↦ ?_⟩
  · rintro ⟨x, hx, rfl⟩
    rcases (mem_totalDiagLine_iff hn ζ₁).mp hx with ⟨a, ha⟩
    refine (mem_totalDiagLine_iff hn ζ₂).mpr ⟨a, fun i ↦ ?_⟩
    rw [ComplexReflectionGroup.diagLinearEquiv_apply, ha i]
    by_cases hi : i = ⟨0, hn⟩
    · simp [η, hi]
    · simp only [η, hi, ↓reduceDIte, Subgroup.coe_div, Units.val_div_eq_div_val]
      rw [← mul_assoc, div_mul_cancel₀ _ (ζ₁ ⟨i, hi⟩ : ℂˣ).ne_zero]
  · rcases (mem_totalDiagLine_iff hn ζ₂).mp hy with ⟨a, ha⟩
    let x : Fin n → ℂ := fun i ↦
      (if h : i = ⟨0, hn⟩ then 1 else ((ζ₁ ⟨i, h⟩ : ℂˣ) : ℂ)) * a
    refine ⟨x, (mem_totalDiagLine_iff hn ζ₁).mpr ⟨a, fun _ ↦ rfl⟩, funext fun i ↦ ?_⟩
    rw [ComplexReflectionGroup.diagLinearEquiv_apply, ha i]
    by_cases hi : i = ⟨0, hn⟩
    · simp [η, x, hi]
    · simp only [η, x, hi, ↓reduceDIte, Subgroup.coe_div, Units.val_div_eq_div_val]
      rw [← mul_assoc, div_mul_cancel₀ _ (ζ₁ ⟨i, hi⟩ : ℂˣ).ne_zero]

end TotalDiagonalGeometry

section DualCoordsOnTotalDiagonal

/-- Evaluation of $U_k$ on $\mathcal{T}$: for $1 \le k \le n$ and $x \in \mathcal{T}$,
$U_1(x) = x_1^r$ and $U_k(x) = 0$ for $2 \le k \le n$. -/
theorem cor_diag_eval_grnDualCoord_of_mem_totalDiagonal {n k r : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) {x : Fin n → ℂ} (hx : x ∈ totalDiagonal n r) :
    MvPolynomial.eval x (grnDualCoord n k r ℂ) =
      if k = 1 then x ⟨0, hk.trans hkn⟩ ^ r else 0 := by
  have hpow : powVec r x = fun _ ↦ x ⟨0, hk.trans hkn⟩ ^ r := funext fun i ↦ by
    rw [powVec_apply]
    exact hx i ⟨0, hk.trans hkn⟩
  rw [eval_grnDualCoord, hpow, fact_L_dualSymmY_const ℂ hk hkn]

/-- Evaluation of $U_k$ along the line $L_\zeta$: at
$x^0 = (a, \zeta_2 a, \dots, \zeta_n a) \in L_\zeta$, $U_1(x^0) = a^r$ and $U_k(x^0) = 0$ for
$2 \le k \le n$. -/
theorem cor_diag_eval_grnDualCoord_of_mem_totalDiagLine {n k r : ℕ} (hn : 1 ≤ n)
    (hk : 1 ≤ k) (hkn : k ≤ n) (ζ : {i : Fin n // i ≠ ⟨0, hn⟩} → rootsOfUnity r ℂ) (a : ℂ) :
    MvPolynomial.eval
        (fun i ↦ (if h : i = ⟨0, hn⟩ then 1 else ((ζ ⟨i, h⟩ : ℂˣ) : ℂ)) * a)
        (grnDualCoord n k r ℂ) =
      if k = 1 then a ^ r else 0 := by
  have hx := totalDiagLine_subset_totalDiagonal hn ζ
    ((mem_totalDiagLine_iff hn ζ).mpr ⟨a, fun _ ↦ rfl⟩)
  simpa using cor_diag_eval_grnDualCoord_of_mem_totalDiagonal hk hkn hx

/-- Algebraic characterization of $\mathcal{T}$: for $n \ge 1$, $x \in \mathcal{T}$ if and only if
$U_2(x) = \cdots = U_n(x) = 0$. -/
theorem cor_diag_totalDiagonal_iff {n : ℕ} (hn : 1 ≤ n) (r : ℕ) (x : Fin n → ℂ) :
    x ∈ totalDiagonal n r ↔
      ∀ k : ℕ, 2 ≤ k → k ≤ n → MvPolynomial.eval x (grnDualCoord n k r ℂ) = 0 := by
  simp only [eval_grnDualCoord]
  rw [fact_L_totalDiag_iff hn (powVec r x), mem_totalDiagonal_iff_powVec]

theorem totalDiagonal_eq_setOf_eval_grnDualCoord {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    totalDiagonal n r =
      {x : Fin n → ℂ | ∀ k : ℕ, 2 ≤ k → k ≤ n → MvPolynomial.eval x (grnDualCoord n k r ℂ) = 0} :=
  Set.ext fun x ↦ cor_diag_totalDiagonal_iff hn r x

end DualCoordsOnTotalDiagonal

section DeltaDerivativesOnTotalDiagonal

/-- Iterated $\Delta$-derivative $\Delta_{i_1} \cdots \Delta_{i_d} \varphi(x)$ along a list of
coordinate indices. -/
noncomputable def deltaSeq (r : ℕ) {n : ℕ} (seq : List (Fin n)) (φ : (Fin n → ℂ) → ℂ) :
    (Fin n → ℂ) → ℂ :=
  seq.foldr (deltaOp r) φ

theorem deltaSeq_def (r : ℕ) {n : ℕ} (seq : List (Fin n)) (φ : (Fin n → ℂ) → ℂ)
    (x : Fin n → ℂ) :
    deltaSeq r seq φ x = seq.foldr (deltaOp r) φ x := rfl

@[simp]
theorem deltaSeq_nil (r : ℕ) {n : ℕ} (φ : (Fin n → ℂ) → ℂ) :
    deltaSeq r ([] : List (Fin n)) φ = φ := rfl

@[simp]
theorem deltaSeq_cons (r : ℕ) {n : ℕ} (i : Fin n) (seq : List (Fin n))
    (φ : (Fin n → ℂ) → ℂ) :
    deltaSeq r (i :: seq) φ = deltaOp r i (deltaSeq r seq φ) := rfl

/-- When $r = 1$, $\Delta_i$ agrees with $\partial_{x_i}$ everywhere. -/
theorem deltaOp_one {n : ℕ} (i : Fin n) (φ : (Fin n → ℂ) → ℂ) (x : Fin n → ℂ) :
    deltaOp 1 i φ x = partialDeriv i φ x := by
  simp [deltaOp_def]

/-- When $r = 1$, `deltaSeq 1 seq` agrees with `iterPartialDeriv seq` everywhere. -/
theorem deltaSeq_one {n : ℕ} (seq : List (Fin n)) (φ : (Fin n → ℂ) → ℂ) (x : Fin n → ℂ) :
    deltaSeq 1 seq φ x = iterPartialDeriv seq φ x := by
  induction seq generalizing x with
  | nil => rfl
  | cons i seq ih =>
    simp only [deltaSeq_cons, iterPartialDeriv_cons, deltaOp_one]
    rw [show deltaSeq 1 seq φ = iterPartialDeriv seq φ from funext ih]

/-- Iterated partial derivatives along a list preserve complex differentiability on open sets. -/
theorem differentiableOn_iterPartialDeriv {n : ℕ} (seq : List (Fin n))
    {η : (Fin n → ℂ) → ℂ} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    (hη : DifferentiableOn ℂ η U) :
    DifferentiableOn ℂ (iterPartialDeriv seq η) U := by
  induction seq with
  | nil => exact hη
  | cons i seq ih =>
    rw [iterPartialDeriv_cons]
    exact differentiableOn_partialDeriv i hU ih

/-- Transfer of iterated $\Delta$-derivatives on $\Omega$: for $r \ge 1$, $x_0 \in \Omega$, and
$\eta$ holomorphic on an open set $U$ containing $(x_0)^r$,
$\Delta_{i_1} \cdots \Delta_{i_d}[\eta(x^r)]_{x_0} =
(\partial_{y_{i_1}} \cdots \partial_{y_{i_d}} \eta)((x_0)^r)$. -/
theorem deltaSeq_transfer {r n : ℕ} (hr : 1 ≤ r) (seq : List (Fin n))
    {η : (Fin n → ℂ) → ℂ} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    (hη : DifferentiableOn ℂ η U) {x₀ : Fin n → ℂ} (hx₀ : x₀ ∈ regularDomain n)
    (hy₀ : powVec r x₀ ∈ U) :
    deltaSeq r seq (fun z ↦ η (powVec r z)) x₀ = iterPartialDeriv seq η (powVec r x₀) := by
  induction seq generalizing x₀ with
  | nil => rfl
  | cons i seq ih =>
    rw [deltaSeq_cons, iterPartialDeriv_cons]
    have hη_seq : DifferentiableAt ℂ (iterPartialDeriv seq η) (powVec r x₀) :=
      (differentiableOn_iterPartialDeriv seq hU hη).differentiableAt (hU.mem_nhds hy₀)
    have hnhds : regularDomain n ∩ powVec r ⁻¹' U ∈ nhds x₀ :=
      (isOpen_regularDomain n |>.inter (hU.preimage (continuous_powVec n r))).mem_nhds ⟨hx₀, hy₀⟩
    have hev : deltaSeq r seq (fun z ↦ η (powVec r z)) =ᶠ[nhds x₀]
        fun z ↦ iterPartialDeriv seq η (powVec r z) :=
      Filter.eventually_of_mem hnhds fun z hz ↦ ih hz.1 hz.2
    exact transfer_lemma hr i hx₀ hη_seq hev

private lemma differentiable_eval_mvPolynomial {n : ℕ} (p : MvPolynomial (Fin n) ℂ) :
    Differentiable ℂ (fun y ↦ MvPolynomial.eval y p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [show (fun y ↦ MvPolynomial.eval y (MvPolynomial.C c)) = fun _ ↦ c from
      funext fun _ ↦ MvPolynomial.eval_C _]
    exact differentiable_const c
  | add a b ha hb =>
    rw [show (fun y ↦ MvPolynomial.eval y (a + b)) =
      fun y ↦ MvPolynomial.eval y a + MvPolynomial.eval y b from
        funext fun y ↦ map_add _ a b]
    exact ha.add hb
  | mul_X a j ha =>
    rw [show (fun y ↦ MvPolynomial.eval y (a * MvPolynomial.X j)) =
      fun y ↦ MvPolynomial.eval y a * y j from
        funext fun y ↦ by simp only [map_mul, MvPolynomial.eval_X]]
    exact ha.mul (differentiable_apply j)

private lemma eval_grnDualCoord_fun (n k r : ℕ) :
    (fun z ↦ MvPolynomial.eval z (grnDualCoord n k r ℂ)) =
      fun z ↦ MvPolynomial.eval (powVec r z) (dualSymmY n k ℂ) :=
  funext fun z ↦ eval_grnDualCoord n k r z

private lemma differentiableOn_dualSymmY (n k : ℕ) :
    DifferentiableOn ℂ (fun y ↦ MvPolynomial.eval y (dualSymmY n k ℂ)) Set.univ :=
  (differentiable_eval_mvPolynomial (dualSymmY n k ℂ)).differentiableOn

private lemma powVec_eq_const_of_mem_totalDiagonal {n r : ℕ} {x : Fin n → ℂ}
    (hx : x ∈ totalDiagonal n r) (i : Fin n) :
    powVec r x = fun _ ↦ x i ^ r :=
  funext fun j ↦ by rw [powVec_apply]; exact hx j i

/-- Vanishing of $\Delta$-derivatives on $\mathcal{T} \cap \Omega$: for $r \ge 1$, $1 \le k \le n$,
and a sequence of $d \ge 1$ operators $\Delta_{i_q}$ with $d \neq k$,
$\Delta_{i_1} \cdots \Delta_{i_d} U_k(x) = 0$ at every point $x \in \mathcal{T} \cap \Omega$. -/
theorem prop_thm16delta_deltaSeq_grnDualCoord_totalDiagonal {n k r : ℕ}
    (hr : 1 ≤ r) (hk : 1 ≤ k) (hkn : k ≤ n) (seq : List (Fin n))
    (hpos : 1 ≤ seq.length) (hne : seq.length ≠ k) {x : Fin n → ℂ}
    (hx : x ∈ totalDiagonal n r ∩ regularDomain n) :
    deltaSeq r seq (fun z ↦ MvPolynomial.eval z (grnDualCoord n k r ℂ)) x = 0 := by
  rw [eval_grnDualCoord_fun, deltaSeq_transfer hr seq isOpen_univ
      (differentiableOn_dualSymmY n k) hx.2 (Set.mem_univ _),
    powVec_eq_const_of_mem_totalDiagonal hx.1 ⟨0, hk.trans hkn⟩]
  exact fact_K_iteratedPartialDeriv_dualSymmY_totalDiag hk hkn seq hpos hne _

theorem mem_totalDiagonal_inter_regularDomain_iff {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    {x : Fin n → ℂ} :
    x ∈ totalDiagonal n r ∩ regularDomain n ↔ x ∈ totalDiagonal n r ∧ x ≠ 0 := by
  refine ⟨fun ⟨hxT, hxreg⟩ ↦ ⟨hxT, fun h0 ↦ hxreg ⟨0, hn⟩ (by simp [h0])⟩, ?_⟩
  rintro ⟨hxT, hxne⟩
  refine ⟨hxT, fun i hi0 ↦ ?_⟩
  apply hxne
  ext j
  have hpow : x j ^ r = 0 := by rw [hxT j i, hi0, zero_pow (by omega)]
  exact eq_zero_of_pow_eq_zero hpow

theorem zero_notMem_regularDomain {n : ℕ} (hn : 1 ≤ n) :
    (0 : Fin n → ℂ) ∉ regularDomain n := fun h ↦ h ⟨0, hn⟩ rfl

theorem zero_notMem_extendedDomain {n : ℕ} (hn : 2 ≤ n) :
    (0 : Fin n → ℂ) ∉ extendedDomain n := fun h ↦ by
  rcases h ⟨0, by omega⟩ ⟨1, hn⟩ (by simp [Fin.ext_iff]) with h0 | h1
  · exact h0 rfl
  · exact h1 rfl

end DeltaDerivativesOnTotalDiagonal

section RawDerivativesOnTotalDiagonal

/-- Normalization constant $\gamma_{k, n} := \frac{(-1)^{k-1} (k-1)!}{n^k}$ appearing in raw
coordinate derivatives along $\mathcal{T}$. -/
noncomputable def gammaConst (k n : ℕ) : ℂ :=
  (-1 : ℂ) ^ (k - 1) * ((k - 1).factorial : ℂ) / (n : ℂ) ^ k

theorem gammaConst_def (k n : ℕ) :
    gammaConst k n = (-1 : ℂ) ^ (k - 1) * ((k - 1).factorial : ℂ) / (n : ℂ) ^ k := rfl

theorem gammaConst_ne_zero {k n : ℕ} (hn : 1 ≤ n) : gammaConst k n ≠ 0 := by
  rw [gammaConst_def]
  refine div_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_) ?_
  · exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  · exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))

private lemma iterPartialDeriv_replicate {n : ℕ} (i : Fin n) (j : ℕ)
    (f : (Fin n → ℂ) → ℂ) :
    iterPartialDeriv (List.replicate j i) f = iteratedPartialDeriv i j f := by
  induction j with
  | zero => ext y; rfl
  | succ j ih =>
    rw [List.replicate_succ, iterPartialDeriv_cons, ih, iteratedPartialDeriv_succ]

private lemma iteratedPartialDeriv_dualSymmY_totalDiag {n k j : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) (hj : 1 ≤ j) (hjk : j ≠ k) (i : Fin n) (b : ℂ) :
    iteratedPartialDeriv i j (fun z ↦ MvPolynomial.eval z (dualSymmY n k ℂ)) (fun _ ↦ b) = 0 := by
  rw [← iterPartialDeriv_replicate]
  exact fact_K_iteratedPartialDeriv_dualSymmY_totalDiag hk hkn (List.replicate j i)
    (by simpa using hj) (by simpa using hjk) b

private lemma iteratedPartialDeriv_pow_dualSymmY {n k : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) (i : Fin n) (y : Fin n → ℂ) :
    iteratedPartialDeriv i k (fun z ↦ MvPolynomial.eval z (dualSymmY n k ℂ)) y =
      gammaConst k n := by
  rw [iteratedPartialDeriv_def, gammaConst_def]
  exact fact_L_partialDeriv_pow_dualSymmY hk hkn i y

/-- Unified evaluation of raw coordinate derivatives on $\mathcal{T}$: for $r \ge 1$,
$1 \le k \le n$, $d \ge 1$, and $x \in \mathcal{T}$,
$\partial_{x_i}^d U_k(x) = \kappa_{d,k} x_i^{kr - d} \gamma_{k,n}$ if $k \le d \le k r$, and $0$
otherwise. -/
theorem thm_16brut_eval {n k r d : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hd : 1 ≤ d) {x : Fin n → ℂ} (hx : x ∈ totalDiagonal n r) (i : Fin n) :
    iteratedPartialDeriv i d (fun z ↦ MvPolynomial.eval z (grnDualCoord n k r ℂ)) x =
      if k ≤ d ∧ d ≤ k * r then
        (kappa r d k : ℂ) * x i ^ (k * r - d) * gammaConst k n
      else 0 := by
  rw [eval_grnDualCoord_fun, faa_di_bruno_pow_slice hr hd i isOpen_univ
      (differentiableOn_dualSymmY n k) (Set.mem_univ _),
    powVec_eq_const_of_mem_totalDiagonal hx i]
  by_cases hkd : k ≤ d
  · have hmem : k ∈ Finset.Icc 1 d := Finset.mem_Icc.mpr ⟨hk, hkd⟩
    rw [Finset.sum_eq_single k]
    · simp only [hkd, true_and]
      split_ifs with hle
      · rw [iteratedPartialDeriv_pow_dualSymmY hk hkn i]
      · rfl
    · intro j hj hjk
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      rw [iteratedPartialDeriv_dualSymmY_totalDiag hk hkn hj1 hjk i (x i ^ r)]
      simp
    · intro hmiss; exact absurd hmem hmiss
  · have hnot : ¬ (k ≤ d ∧ d ≤ k * r) := fun h ↦ hkd h.1
    simp only [hnot, ↓reduceIte]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjd : j ≤ d := (Finset.mem_Icc.mp hj).2
    have hjk : j ≠ k := fun h ↦ hkd (h ▸ hjd)
    rw [iteratedPartialDeriv_dualSymmY_totalDiag hk hkn hj1 hjk i (x i ^ r)]
    simp

/-- Vanishing of low-order raw derivatives on $\mathcal{T}$: for $1 \le d < k \le n$, $r \ge 1$,
and $x \in \mathcal{T}$, $\partial_{x_i}^d U_k(x) = 0$. -/
theorem thm_16brut_lt {n k r d : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hd : 1 ≤ d) (hdk : d < k) {x : Fin n → ℂ} (hx : x ∈ totalDiagonal n r) (i : Fin n) :
    iteratedPartialDeriv i d (fun z ↦ MvPolynomial.eval z (grnDualCoord n k r ℂ)) x = 0 := by
  have hnot : ¬ (k ≤ d ∧ d ≤ k * r) := fun h ↦ absurd h.1 (not_le_of_gt hdk)
  simp only [thm_16brut_eval hr hk hkn hd hx i, hnot, ↓reduceIte]

/-- Critical-order raw derivative on $\mathcal{T}$: for $1 \le k \le n$, $r \ge 1$, and
$x \in \mathcal{T}$, $\partial_{x_i}^k U_k(x) = r^k x_i^{k(r-1)} \gamma_{k, n}$. -/
theorem thm_16brut_eq {n k r : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) (hkn : k ≤ n)
    {x : Fin n → ℂ} (hx : x ∈ totalDiagonal n r) (i : Fin n) :
    iteratedPartialDeriv i k (fun z ↦ MvPolynomial.eval z (grnDualCoord n k r ℂ)) x =
      (r : ℂ) ^ k * x i ^ (k * (r - 1)) * gammaConst k n := by
  have hle : k ≤ k * r := Nat.le_mul_of_pos_right k hr
  simp only [thm_16brut_eval hr hk hkn hk hx i, le_rfl, hle, and_self, ↓reduceIte, kappa_self]
  push_cast
  rw [show k * r - k = k * (r - 1) by rw [Nat.mul_sub_left_distrib, mul_one]]

/-- The $k$-th raw coordinate derivative $\partial_{x_i}^k U_k$ vanishes at the origin whenever
$r \ge 2$. -/
theorem thm_16brut_eq_zero_at_zero {n k r : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k) (hkn : k ≤ n)
    (i : Fin n) :
    iteratedPartialDeriv i k (fun z ↦ MvPolynomial.eval z (grnDualCoord n k r ℂ)) 0 = 0 := by
  rw [thm_16brut_eq (by omega) hk hkn (zero_mem_totalDiagonal n r) i]
  have hexp : 1 ≤ k * (r - 1) := Nat.mul_pos hk (by omega)
  simp [zero_pow (by omega : k * (r - 1) ≠ 0)]

/-- The $k$-th raw coordinate derivative $\partial_{x_i}^k U_k(x)$ is nonzero at every point
$x \in \mathcal{T}$ with $x_i \neq 0$. -/
theorem thm_16brut_eq_ne_zero {n k r : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) (hkn : k ≤ n)
    {x : Fin n → ℂ} (hx : x ∈ totalDiagonal n r) {i : Fin n} (hxi : x i ≠ 0) :
    iteratedPartialDeriv i k (fun z ↦ MvPolynomial.eval z (grnDualCoord n k r ℂ)) x ≠ 0 := by
  rw [thm_16brut_eq hr hk hkn hx i]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega)))
    (pow_ne_zero _ hxi)) (gammaConst_ne_zero (hk.trans hkn))

/-- Consistency with $r = 1$: at $r = 1$, $\partial_{x_i}^k U_k(x) = \gamma_{k, n}$
identically on all of $\mathbb{C}^n$. -/
theorem thm_16brut_eq_r_one {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (i : Fin n)
    (x : Fin n → ℂ) :
    iteratedPartialDeriv i k (fun z ↦ MvPolynomial.eval z (grnDualCoord n k 1 ℂ)) x =
      gammaConst k n := by
  have hfn : (fun z ↦ MvPolynomial.eval z (grnDualCoord n k 1 ℂ)) =
      fun z ↦ MvPolynomial.eval z (dualSymmY n k ℂ) := funext fun z ↦ by
    rw [eval_grnDualCoord, show powVec 1 z = z from funext fun j ↦ pow_one (z j)]
  rw [hfn, iteratedPartialDeriv_pow_dualSymmY hk hkn i x]

/-- Intermediate-order raw derivative on $\mathcal{T}$: for $k < d < k r$ ($1 \le k \le n$,
$r \ge 1$) and $x \in \mathcal{T}$,
$\partial_{x_i}^d U_k(x) = \kappa_{d, k} x_i^{kr - d} \gamma_{k, n}$. -/
theorem thm_16brut_gt_lt {n k r d : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hkd : k < d) (hdkr : d < k * r) {x : Fin n → ℂ} (hx : x ∈ totalDiagonal n r)
    (i : Fin n) :
    iteratedPartialDeriv i d (fun z ↦ MvPolynomial.eval z (grnDualCoord n k r ℂ)) x =
      (kappa r d k : ℂ) * x i ^ (k * r - d) * gammaConst k n := by
  rw [thm_16brut_eval (d := d) hr hk hkn (by omega) hx i]
  simp only [hkd.le, hdkr.le, and_self, ↓reduceIte]

/-- For $k < d < k r$, the raw coordinate derivative $\partial_{x_i}^d U_k$ vanishes at the origin
$x = 0$. -/
theorem thm_16brut_gt_lt_zero_at_zero {n k r d : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hkd : k < d) (hdkr : d < k * r) (i : Fin n) :
    iteratedPartialDeriv i d (fun z ↦ MvPolynomial.eval z (grnDualCoord n k r ℂ)) 0 = 0 := by
  rw [thm_16brut_gt_lt hr hk hkn hkd hdkr (zero_mem_totalDiagonal n r) i]
  simp [zero_pow (by omega : k * r - d ≠ 0)]

/-- Top nonvanishing raw derivative on $\mathcal{T}$: for $d = k r$ ($1 \le k \le n$, $r \ge 1$) and
$x \in \mathcal{T}$, $\partial_{x_i}^{kr} U_k(x) = \kappa_{kr, k} \gamma_{k, n}$. -/
theorem thm_16brut_gt_eq {n k r d : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hd : d = k * r) {x : Fin n → ℂ} (hx : x ∈ totalDiagonal n r) (i : Fin n) :
    iteratedPartialDeriv i d (fun z ↦ MvPolynomial.eval z (grnDualCoord n k r ℂ)) x =
      (kappa r (k * r) k : ℂ) * gammaConst k n := by
  subst hd
  have hkkr : k ≤ k * r := Nat.le_mul_of_pos_right k hr
  simp only [thm_16brut_eval hr hk hkn (hk.trans hkkr) hx i, hkkr, le_rfl, and_self, ↓reduceIte,
    Nat.sub_self, pow_zero, mul_one]

/-- Vanishing of supercritical raw derivatives on $\mathcal{T}$: for $d > k r$ ($1 \le k \le n$,
$r \ge 1$) and every $x \in \mathcal{T}$ (including the origin),
$\partial_{x_i}^d U_k(x) = 0$. -/
theorem thm_16brut_gt_gt {n k r d : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hd : k * r < d) {x : Fin n → ℂ} (hx : x ∈ totalDiagonal n r) (i : Fin n) :
    iteratedPartialDeriv i d (fun z ↦ MvPolynomial.eval z (grnDualCoord n k r ℂ)) x = 0 := by
  have hd1 : 1 ≤ d := (hk.trans (Nat.le_mul_of_pos_right k hr)).trans hd.le
  have hnot : ¬ (k ≤ d ∧ d ≤ k * r) := fun h ↦ absurd h.2 (not_le_of_gt hd)
  simp only [thm_16brut_eval hr hk hkn hd1 hx i, hnot, ↓reduceIte]

/-- Raw pure coordinate derivatives $\partial_{x_i}^d U_k$ on $\mathcal{T}$ across all order
regimes $d \ge 1$. -/
theorem thm_16brut {n k r : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) (hkn : k ≤ n)
    {x : Fin n → ℂ} (hx : x ∈ totalDiagonal n r) (i : Fin n) :
    (∀ d : ℕ, 1 ≤ d → d < k →
      iteratedPartialDeriv i d (fun z ↦ MvPolynomial.eval z (grnDualCoord n k r ℂ)) x = 0) ∧
    (iteratedPartialDeriv i k (fun z ↦ MvPolynomial.eval z (grnDualCoord n k r ℂ)) x =
      (r : ℂ) ^ k * x i ^ (k * (r - 1)) * gammaConst k n) ∧
    (∀ d : ℕ, k < d → d < k * r →
      iteratedPartialDeriv i d (fun z ↦ MvPolynomial.eval z (grnDualCoord n k r ℂ)) x =
        (kappa r d k : ℂ) * x i ^ (k * r - d) * gammaConst k n) ∧
    (iteratedPartialDeriv i (k * r) (fun z ↦ MvPolynomial.eval z (grnDualCoord n k r ℂ)) x =
      (kappa r (k * r) k : ℂ) * gammaConst k n) ∧
    (∀ d : ℕ, k * r < d →
      iteratedPartialDeriv i d (fun z ↦ MvPolynomial.eval z (grnDualCoord n k r ℂ)) x = 0) :=
  ⟨fun _ hd hdk ↦ thm_16brut_lt hr hk hkn hd hdk hx i,
   thm_16brut_eq hr hk hkn hx i,
   fun _ hkd hdkr ↦ thm_16brut_gt_lt hr hk hkn hkd hdkr hx i,
   thm_16brut_gt_eq hr hk hkn rfl hx i,
   fun _ hd ↦ thm_16brut_gt_gt hr hk hkn hd hx i⟩

end RawDerivativesOnTotalDiagonal

section MixedDerivativesOnTotalDiagonal

private lemma iterPartialDeriv_append {n : ℕ} (s₁ s₂ : List (Fin n)) (f : (Fin n → ℂ) → ℂ) :
    iterPartialDeriv (s₁ ++ s₂) f = iterPartialDeriv s₁ (iterPartialDeriv s₂ f) := by
  induction s₁ with
  | nil => rfl
  | cons a s₁ ih => simp only [List.cons_append, iterPartialDeriv_cons, ih]

/-- List of coordinate indices corresponding to `mixedOp idx j`. -/
def mixedOpSeq {n : ℕ} : ∀ {p : ℕ}, (Fin p → Fin n) → (Fin p → ℕ) → List (Fin n)
  | 0, _, _ => []
  | p + 1, idx, j =>
      List.replicate (j (Fin.last p)) (idx (Fin.last p)) ++
        mixedOpSeq (idx ∘ Fin.castSucc) (j ∘ Fin.castSucc)

theorem length_mixedOpSeq {n p : ℕ} (idx : Fin p → Fin n) (j : Fin p → ℕ) :
    (mixedOpSeq idx j).length = ∑ l : Fin p, j l := by
  induction p with
  | zero => simp [mixedOpSeq]
  | succ p ih =>
    rw [mixedOpSeq, List.length_append, List.length_replicate,
      ih (idx ∘ Fin.castSucc) (j ∘ Fin.castSucc), Fin.sum_univ_castSucc, add_comm]
    rfl

/-- Compatibility between `mixedOp` and `iterPartialDeriv` via `mixedOpSeq`. -/
theorem mixedOp_eq_iterPartialDeriv_concat {n p : ℕ} (idx : Fin p → Fin n) (j : Fin p → ℕ)
    (f : (Fin n → ℂ) → ℂ) (y : Fin n → ℂ) :
    mixedOp idx j f y = iterPartialDeriv (mixedOpSeq idx j) f y := by
  induction p generalizing f y with
  | zero => rfl
  | succ p ih =>
    rw [mixedOp_succ_last, mixedOpSeq, iterPartialDeriv_append, iterPartialDeriv_replicate]
    have hinner : mixedOp (idx ∘ Fin.castSucc) (j ∘ Fin.castSucc) f =
        iterPartialDeriv (mixedOpSeq (idx ∘ Fin.castSucc) (j ∘ Fin.castSucc)) f :=
      funext fun z ↦ ih _ _ f z
    rw [hinner]

/-- Mixed raw derivatives of $U_k$ on $\mathcal{T}$: for $r \ge 1$, $p \ge 1$, $1 \le k \le n$,
distinct indices `idx : Fin p → Fin n`, orders `d l ≥ 1`, and $x^0 \in \mathcal{T}$,
$\prod_{l=1}^p \partial_{x_{i_l}}^{d_l} U_k(x^0)$ reduces to the sum over tuples
$1 \le j_l \le d_l$ satisfying $\sum_l j_l = k$. -/
theorem cor_mixed_U_k {n p k r : ℕ} (hr : 1 ≤ r) (hp : 1 ≤ p) (hk : 1 ≤ k) (hkn : k ≤ n)
    {idx : Fin p → Fin n} (hidx : Function.Injective idx) {d : Fin p → ℕ}
    (hd : ∀ l, 1 ≤ d l) {x₀ : Fin n → ℂ} (hx₀ : x₀ ∈ totalDiagonal n r) :
    mixedOp idx d (fun z ↦ MvPolynomial.eval z (grnDualCoord n k r ℂ)) x₀ =
      ∑ j ∈ (Fintype.piFinset fun l : Fin p ↦ Finset.Icc 1 (d l)).filter
          (fun j ↦ ∑ l, j l = k),
        (∏ l : Fin p, if d l ≤ j l * r then
          (kappa r (d l) (j l) : ℂ) * (x₀ (idx l)) ^ (j l * r - d l) else 0) *
          mixedOp idx j (fun y ↦ MvPolynomial.eval y (dualSymmY n k ℂ)) (powVec r x₀) := by
  classical
  rw [eval_grnDualCoord_fun, faa_di_bruno_pow_mixed hr hp hidx hd isOpen_univ
    (differentiableOn_dualSymmY n k) (Set.mem_univ _), Finset.sum_filter]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  by_cases hsum : ∑ l, j l = k
  · simp [hsum]
  · simp only [hsum, ↓reduceIte]
    have hpos : 1 ≤ (mixedOpSeq idx j).length := by
      rw [length_mixedOpSeq]
      have h0 : 1 ≤ j ⟨0, hp⟩ := (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hj ⟨0, hp⟩)).1
      exact h0.trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ (⟨0, hp⟩ : Fin p)))
    have hne : (mixedOpSeq idx j).length ≠ k := by rw [length_mixedOpSeq]; exact hsum
    rw [mixedOp_eq_iterPartialDeriv_concat,
      powVec_eq_const_of_mem_totalDiagonal hx₀ ⟨0, hk.trans hkn⟩,
      fact_K_iteratedPartialDeriv_dualSymmY_totalDiag hk hkn (mixedOpSeq idx j) hpos hne _,
      mul_zero]

/-- Vanishing of low total-order mixed raw derivatives on $\mathcal{T}$: if $\sum_l d_l < k$,
then the filtered sum is empty and $\prod_{l=1}^p \partial_{x_{i_l}}^{d_l} U_k(x^0) = 0$. -/
theorem cor_mixed_U_k_eq_zero_of_sum_lt {n p k r : ℕ} (hr : 1 ≤ r) (hp : 1 ≤ p)
    (hk : 1 ≤ k) (hkn : k ≤ n) {idx : Fin p → Fin n} (hidx : Function.Injective idx)
    {d : Fin p → ℕ} (hd : ∀ l, 1 ≤ d l) (hsum : ∑ l, d l < k) {x₀ : Fin n → ℂ}
    (hx₀ : x₀ ∈ totalDiagonal n r) :
    mixedOp idx d (fun z ↦ MvPolynomial.eval z (grnDualCoord n k r ℂ)) x₀ = 0 := by
  classical
  rw [cor_mixed_U_k hr hp hk hkn hidx hd hx₀]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  exfalso
  rw [Finset.mem_filter, Fintype.mem_piFinset] at hj
  have hle : ∑ l : Fin p, j l ≤ ∑ l : Fin p, d l :=
    Finset.sum_le_sum fun l _ ↦ (Finset.mem_Icc.mp (hj.1 l)).2
  omega

/-- Each $k$-th order factor $\partial_{y_{i_1}}^{j_1} \cdots \partial_{y_{i_p}}^{j_p} u_k(y)$
is constant on all of $\mathbb{C}^n$. -/
theorem mixedOp_dualSymmY_eq_const {n p k : ℕ} {idx : Fin p → Fin n} {j : Fin p → ℕ}
    (hj : ∑ l, j l = k) (y : Fin n → ℂ) :
    mixedOp idx j (fun z ↦ MvPolynomial.eval z (dualSymmY n k ℂ)) y =
      mixedOp idx j (fun z ↦ MvPolynomial.eval z (dualSymmY n k ℂ)) 0 := by
  have hhom : ∀ (seq : List (Fin n)) (m : ℕ) (q : MvPolynomial (Fin n) ℂ),
      (∀ d : Fin n →₀ ℕ, q.coeff d ≠ 0 → ∑ l : Fin n, d l = m) →
      ∀ d : Fin n →₀ ℕ, (pderivSeq ℂ seq q).coeff d ≠ 0 →
        ∑ l : Fin n, d l = m - seq.length := by
    intro seq
    induction seq with
    | nil => intro m q hq d hd; simpa using hq d hd
    | cons i seq ih =>
      intro m q hq d hd
      rw [pderivSeq_cons, MvPolynomial.coeff_pderiv] at hd
      have hnz : (pderivSeq ℂ seq q).coeff (d + Finsupp.single i 1) ≠ 0 := fun h0 ↦
        hd (by simp [h0])
      have hsum := ih m q hq (d + Finsupp.single i 1) hnz
      have hadd : ∑ l : Fin n, (d + Finsupp.single i (1 : ℕ)) l = (∑ l : Fin n, d l) + 1 := by
        simp_rw [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single i (fun l _ hli ↦ by simp [Finsupp.single_eq_of_ne hli])
          (fun hi ↦ absurd (Finset.mem_univ i) hi), Finsupp.single_eq_same]
      rw [hadd] at hsum
      simp only [List.length_cons]
      omega
  have hdeg : ∀ d : Fin n →₀ ℕ,
      (pderivSeq ℂ (mixedOpSeq idx j) (dualSymmY n k ℂ)).coeff d ≠ 0 →
        ∑ l : Fin n, d l = 0 := by
    have h0 := hhom (mixedOpSeq idx j) k (dualSymmY n k ℂ) fun d hd ↦ by
      have hw := isHomogeneous_dualSymmY n k ℂ hd
      rw [Finsupp.weight_apply, Finsupp.sum_fintype] at hw
      · simpa using hw
      · intro; simp
    simpa [length_mixedOpSeq, hj, Nat.sub_self] using h0
  set P := pderivSeq ℂ (mixedOpSeq idx j) (dualSymmY n k ℂ)
  have hP_eval : ∀ z : Fin n → ℂ, MvPolynomial.eval z P = P.coeff 0 := fun z ↦ by
    rw [MvPolynomial.eval_eq']
    rw [Finset.sum_eq_single 0]
    · simp
    · intro d hd hd0
      have hd_zero : d = 0 := by
        have hs := hdeg d (MvPolynomial.mem_support_iff.mp hd)
        rw [Finset.sum_eq_zero_iff] at hs
        exact Finsupp.ext fun l ↦ hs l (Finset.mem_univ l)
      exact absurd hd_zero hd0
    · intro h0
      simp [MvPolynomial.notMem_support_iff.mp h0]
  rw [mixedOp_eq_iterPartialDeriv_concat, mixedOp_eq_iterPartialDeriv_concat,
    iterPartialDeriv_eval, iterPartialDeriv_eval, hP_eval y, hP_eval 0]

end MixedDerivativesOnTotalDiagonal

end Papers.arxiv_2608_18139

end
