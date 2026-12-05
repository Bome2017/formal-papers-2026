module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Ermes Franch, Chunlei Li, Angelica Piccirillo,
"Decoding Desarguesian spread codes beyond half minimum distance",
arXiv:2607.16890 (v1), https://arxiv.org/abs/2607.16890v1.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2607_16890/README.md.
-/

public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.RingTheory.Trace.Basic
public import Papers.arxiv_2607_16890.LowDimExpansionProb
import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomialBounds
import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.FieldTheory.Perfect
import TauCeti.SetTheory.Cardinal.Finite

/-!
# Trace Duality and Full-Space Expansion Probability Bounds

Formalizes the trace-duality characterization and probabilistic full-space expansion lower
bounds ($\alpha \beta \ge n$) for Grassmannian subspaces, linearly independent tuples,
unconstrained tuples in $(E^\times)^\alpha$ and $E^\alpha$, and subfield expansions over
$(K^\times)^s$ from Proposition 3 and Corollary 2 of Ermes Franch, Chunlei Li, and Angelica
Piccirillo, *"Decoding Desarguesian spread codes beyond half minimum distance"*
(`arXiv:2607.16890v1`).

## Main declarations

* `traceForm_nondegenerate_of_finite`,
  `mulSubspace_ne_top_iff_exists_scaledSubspace_le_orthogonal`,
  `mulSubspace_ne_top_iff_exists_finrank_one_le_orthogonal`, `orthogonalFinrankEquiv`,
  `natCard_finrank_eq_and_scaledSubspace_le_orthogonal`, `qBinom_sub_le_zpow_mul`,
  `prob_mulSubspace_eq_top_grassmannian`, `prob_mulSubspace_eq_top_of_linearIndependent`:
  trace-duality characterization and full-space expansion probability lower bounds
  ($\alpha \beta \ge n$).
* `prod_range_sub_eq_prod_Icc`, `prob_linearIndependent_tuple_eq_prod_range`,
  `prob_linearIndependent_tuple_eq_prod_Icc`, `prob_linearIndependent_nonzero_tuple_ge`,
  `prob_mulSubspace_eq_top_nonzero_tuple`, `prob_mulSubspace_eq_top_tuple`,
  `prob_expandSubspace_eq_scaledSubspace_nonzero_tuple`: unconstrained tuple independence
  probabilities and full-space expansion bounds over $(E^\times)^\alpha$, $E^\alpha$, and
  $(K^\times)^s$.

## Source correspondence

* `Decoding.tex`:
  * Proposition 3 (`\label{prop: expected dimension of the expansion when alpha x beta geq n}`,
    lines 437–457): `mulSubspace_ne_top_iff_exists_scaledSubspace_le_orthogonal`,
    `natCard_finrank_eq_and_scaledSubspace_le_orthogonal`,
    `prob_mulSubspace_eq_top_grassmannian`, `prob_mulSubspace_eq_top_of_linearIndependent`.
  * Corollary 2 (`\label{cor:expected_dimension_without_independence}`, lines 458–473):
    `prob_mulSubspace_eq_top_nonzero_tuple`, `prob_mulSubspace_eq_top_tuple`.
  * Subfield full-expansion remark (line 474):
    `prob_expandSubspace_eq_scaledSubspace_nonzero_tuple`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_16890

open SubspaceCode

/-! ### 1. Trace duality and full-space expansion probability -/

section FullSpaceExpansion

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- Over a finite base field $F$, the trace bilinear form on any finite extension $E / F$ is
nondegenerate. -/
theorem traceForm_nondegenerate_of_finite [Finite F] [FiniteDimensional F E] :
    (Algebra.traceForm F E).Nondegenerate := by
  have : PerfectField F := PerfectField.ofFinite
  exact traceForm_nondegenerate F E

/-- A product subspace $A \cdot B \le E$ is proper if and only if there exists $y \in E^\times$
such that $y B \le A^\perp$ with respect to the trace form of $E / F$. -/
theorem mulSubspace_ne_top_iff_exists_scaledSubspace_le_orthogonal [Finite F]
    [FiniteDimensional F E] (A B : Submodule F E) :
    mulSubspace A B ≠ ⊤ ↔
      ∃ y : E, y ≠ 0 ∧ scaledSubspace F y B ≤ (Algebra.traceForm F E).orthogonal A := by
  have hnd := traceForm_nondegenerate_of_finite (F := F) (E := E)
  have hrefl := (Algebra.traceForm_isSymm F (S := E)).isRefl
  have hne_iff : mulSubspace A B ≠ ⊤ ↔
      ∃ y : E, y ≠ 0 ∧ y ∈ (Algebra.traceForm F E).orthogonal (mulSubspace A B) := by
    constructor
    · intro hne
      have hbot : (Algebra.traceForm F E).orthogonal (mulSubspace A B) ≠ ⊥ := by
        intro h0
        have htop := congrArg (Algebra.traceForm F E).orthogonal h0
        rw [LinearMap.BilinForm.orthogonal_orthogonal hnd hrefl,
          LinearMap.BilinForm.orthogonal_bot] at htop
        exact hne htop
      obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      exact ⟨y, hy0, hy⟩
    · rintro ⟨y, hy0, hy⟩ htop
      rw [htop, LinearMap.BilinForm.orthogonal_top_eq_bot hnd, Submodule.mem_bot] at hy
      exact hy0 hy
  rw [hne_iff]
  refine exists_congr fun y ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro hy z hz
    rcases mem_scaledSubspace_iff.mp hz with ⟨b, hbB, rfl⟩
    rw [LinearMap.BilinForm.mem_orthogonal_iff] at hy ⊢
    intro a haA
    have h0 := hy (a * b) (mul_mem_mulSubspace haA hbB)
    simpa only [Algebra.traceForm_apply, mul_assoc, mul_comm b y] using h0
  · intro hle
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro z hz
    have hmem : z ∈ (mulSubspace A B) := hz
    have hker : mulSubspace A B ≤
        LinearMap.ker ((Algebra.traceForm F E).flip y) := by
      rw [mulSubspace_le_iff]
      intro a haA b hbB
      rw [LinearMap.mem_ker, LinearMap.BilinForm.flip_apply]
      have h1 := (LinearMap.BilinForm.mem_orthogonal_iff.mp
        (hle (mem_scaledSubspace_iff.mpr ⟨b, hbB, rfl⟩))) a haA
      simpa only [Algebra.traceForm_apply, mul_assoc, mul_comm y b] using h1
    exact LinearMap.mem_ker.mp (hker hmem)

/-- A product subspace $A \cdot B \le E$ is proper if and only if there exists a $1$-dimensional
subspace $L \le E$ such that $L \cdot B \le A^\perp$ with respect to the trace form of $E / F$. -/
theorem mulSubspace_ne_top_iff_exists_finrank_one_le_orthogonal [Finite F]
    [FiniteDimensional F E] (A B : Submodule F E) :
    mulSubspace A B ≠ ⊤ ↔
      ∃ L : Submodule F E, Module.finrank F L = 1 ∧
        mulSubspace L B ≤ (Algebra.traceForm F E).orthogonal A := by
  rw [mulSubspace_ne_top_iff_exists_scaledSubspace_le_orthogonal]
  constructor
  · rintro ⟨y, hy0, hle⟩
    exact ⟨Submodule.span F {y}, finrank_span_singleton hy0, by
      rwa [mulSubspace_span_singleton_left]⟩
  · rintro ⟨L, hL1, hle⟩
    obtain ⟨y, hy0, hy_span⟩ := finrank_eq_one_iff'.mp hL1
    have hyE0 : (y : E) ≠ 0 := fun h ↦ hy0 (Subtype.ext h)
    have hL_eq : L = Submodule.span F {(y : E)} := Submodule.eq_of_le_of_finrank_eq
      (fun w hw ↦ let ⟨c, hc⟩ := hy_span ⟨w, hw⟩; Submodule.mem_span_singleton.mpr ⟨c,
        congrArg Subtype.val hc⟩)
      (by rw [hL1, finrank_span_singleton hyE0])
    rw [hL_eq, mulSubspace_span_singleton_left] at hle
    exact ⟨(y : E), hyE0, hle⟩

variable (F E) in
/-- Trace-orthogonal complement defines an equivalence between $\alpha$-dimensional subspaces and
$(\dim_F E - \alpha)$-dimensional subspaces of $E$. -/
noncomputable def orthogonalFinrankEquiv [Finite F] [FiniteDimensional F E] {α : ℕ}
    (hα : α ≤ Module.finrank F E) :
    {A : Submodule F E // Module.finrank F A = α} ≃
      {W : Submodule F E // Module.finrank F W = Module.finrank F E - α} where
  toFun A :=
    ⟨(Algebra.traceForm F E).orthogonal A.1, by
      have hnd := traceForm_nondegenerate_of_finite (F := F) (E := E)
      rw [LinearMap.BilinForm.finrank_orthogonal hnd, A.2]⟩
  invFun W :=
    ⟨(Algebra.traceForm F E).orthogonal W.1, by
      have hnd := traceForm_nondegenerate_of_finite (F := F) (E := E)
      rw [LinearMap.BilinForm.finrank_orthogonal hnd, W.2]
      omega⟩
  left_inv A := Subtype.ext (LinearMap.BilinForm.orthogonal_orthogonal
    (traceForm_nondegenerate_of_finite (F := F) (E := E))
    (Algebra.traceForm_isSymm F (S := E)).isRefl A.1)
  right_inv W := Subtype.ext (LinearMap.BilinForm.orthogonal_orthogonal
    (traceForm_nondegenerate_of_finite (F := F) (E := E))
    (Algebra.traceForm_isSymm F (S := E)).isRefl W.1)

/-- Definitional characterization of `orthogonalFinrankEquiv`. -/
lemma orthogonalFinrankEquiv_def [Finite F] [FiniteDimensional F E] {α : ℕ}
    (hα : α ≤ Module.finrank F E) (A : {A : Submodule F E // Module.finrank F A = α}) :
    (orthogonalFinrankEquiv F E hα A).1 = (Algebra.traceForm F E).orthogonal A.1 := by
  rfl

/-- Evaluation of `orthogonalFinrankEquiv` on an $\alpha$-dimensional subspace. -/
@[simp, grind =] lemma orthogonalFinrankEquiv_apply [Finite F] [FiniteDimensional F E] {α : ℕ}
    (hα : α ≤ Module.finrank F E) (A : {A : Submodule F E // Module.finrank F A = α}) :
    (orthogonalFinrankEquiv F E hα A : Submodule F E) = (Algebra.traceForm F E).orthogonal A.1 := by
  rfl

/-- Evaluation of the inverse of `orthogonalFinrankEquiv` on a $(\dim_F E - \alpha)$-dimensional
subspace. -/
@[simp, grind =] lemma orthogonalFinrankEquiv_symm_apply [Finite F] [FiniteDimensional F E]
    {α : ℕ} (hα : α ≤ Module.finrank F E)
    (W : {W : Submodule F E // Module.finrank F W = Module.finrank F E - α}) :
    ((orthogonalFinrankEquiv F E hα).symm W : Submodule F E) =
      (Algebra.traceForm F E).orthogonal W.1 := by
  rfl

/-- For a fixed nonzero $y \in E^\times$ and $\alpha \le \dim_F E$, the number of
$\alpha$-dimensional subspaces $A \le E$ with $y B \le A^\perp$ equals
$\mathrm{qBinom}\,|F|\,(\dim_F E - \dim_F B)\,\alpha$. -/
theorem natCard_finrank_eq_and_scaledSubspace_le_orthogonal [Finite F] [FiniteDimensional F E]
    {B : Submodule F E} {y : E} (hy : y ≠ 0) {α : ℕ} (hα : α ≤ Module.finrank F E) :
    Nat.card {A : Submodule F E // Module.finrank F A = α ∧
        scaledSubspace F y B ≤ (Algebra.traceForm F E).orthogonal A} =
      qBinom (Nat.card F) (Module.finrank F E - Module.finrank F B) α := by
  set C := scaledSubspace F y B
  have hdimC : Module.finrank F C = Module.finrank F B := finrank_scaledSubspace hy B
  have hnd := traceForm_nondegenerate_of_finite (F := F) (E := E)
  have hrefl := (Algebra.traceForm_isSymm F (S := E)).isRefl
  let e : {A : Submodule F E // Module.finrank F A = α ∧
        C ≤ (Algebra.traceForm F E).orthogonal A} ≃
      {W : Submodule F E // C ≤ W ∧ W ≤ ⊤ ∧ Module.finrank F W = Module.finrank F E - α} :=
    { toFun := fun ⟨A, hA, hle⟩ ↦
        ⟨(Algebra.traceForm F E).orthogonal A, hle, le_top, by
          rw [LinearMap.BilinForm.finrank_orthogonal hnd, hA]⟩
      invFun := fun ⟨W, hCW, _, hW⟩ ↦
        ⟨(Algebra.traceForm F E).orthogonal W, by
          rw [LinearMap.BilinForm.finrank_orthogonal hnd, hW]; omega, by
          rwa [LinearMap.BilinForm.orthogonal_orthogonal hnd hrefl]⟩
      left_inv := fun ⟨A, _, _⟩ ↦
        Subtype.ext (LinearMap.BilinForm.orthogonal_orthogonal hnd hrefl A)
      right_inv := fun ⟨W, _, _, _⟩ ↦
        Subtype.ext (LinearMap.BilinForm.orthogonal_orthogonal hnd hrefl W) }
  rw [Nat.card_congr e]
  by_cases hle : Module.finrank F B ≤ Module.finrank F E - α
  · have hsum : Module.finrank F C + (Module.finrank F E - α - Module.finrank F B) =
        Module.finrank F E - α := by rw [hdimC]; omega
    have hcard := Submodule.natCard_le_and_le_and_finrank_eq (F := F) (V := E) (u := C)
      (a := ⊤) le_top (Module.finrank F E - α - Module.finrank F B)
    rw [hsum] at hcard
    rw [hcard, finrank_top, hdimC]
    have hsub : Module.finrank F E - α - Module.finrank F B =
        (Module.finrank F E - Module.finrank F B) - α := by omega
    rw [hsub, qBinom_symm (Nat.card F) (by omega : α ≤ Module.finrank F E - Module.finrank F B)]
  · have hzero : Nat.card {W : Submodule F E // C ≤ W ∧ W ≤ ⊤ ∧
        Module.finrank F W = Module.finrank F E - α} = 0 :=
      Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨W, hCW, _, hW⟩ ↦ hle (by
        have hmono := Submodule.finrank_mono hCW; omega)⟩)
    have hBn := Submodule.finrank_le B
    rw [hzero, qBinom_eq_zero_of_lt (Nat.card F) (by omega)]

/-- Iterated Gaussian binomial decrease: for $q \ge 1$ and $\beta \le n$,
$\mathrm{qBinom}\,q\,(n - \beta)\,\alpha \le q^{-\alpha \beta}\,\mathrm{qBinom}\,q\,n\,\alpha$
in $\mathbb{Q}$. -/
theorem qBinom_sub_le_zpow_mul {q : ℕ} (hq : 0 < q) {n β : ℕ} (hβ : β ≤ n) (α : ℕ) :
    ((qBinom q (n - β) α : ℕ) : ℚ) ≤
      (q : ℚ) ^ (-((α * β : ℕ) : ℤ)) * ((qBinom q n α : ℕ) : ℚ) := by
  have hreal : ∀ b ≤ n, ((qBinom q (n - b) α : ℕ) : ℝ) ≤
      ((q : ℝ)⁻¹ ^ α) ^ b * ((qBinom q n α : ℕ) : ℝ) := by
    intro b hb
    induction b with
    | zero => simp
    | succ b ih =>
      have hb' : b ≤ n := Nat.le_of_succ_le hb
      have h1 : 1 ≤ n - b := by omega
      have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
      have hstep := qBinom_sub_one_le hqR h1 α
      rw [← qBinom_natCast (R := ℝ), ← qBinom_natCast (R := ℝ)] at hstep
      have hsub : n - (b + 1) = (n - b) - 1 := by omega
      rw [hsub, pow_succ']
      calc ((qBinom q (n - b - 1) α : ℕ) : ℝ)
          ≤ (q : ℝ)⁻¹ ^ α * ((qBinom q (n - b) α : ℕ) : ℝ) := hstep
        _ ≤ (q : ℝ)⁻¹ ^ α * (((q : ℝ)⁻¹ ^ α) ^ b * ((qBinom q n α : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left (ih hb') (pow_nonneg (inv_nonneg.mpr hqR.le) α)
        _ = (q : ℝ)⁻¹ ^ α * ((q : ℝ)⁻¹ ^ α) ^ b * ((qBinom q n α : ℕ) : ℝ) := by ring
  have hR := hreal β hβ
  rw [← pow_mul, inv_pow, ← zpow_natCast, ← zpow_neg] at hR
  have hcast : (((qBinom q (n - β) α : ℕ) : ℚ) : ℝ) ≤
      (((q : ℚ) ^ (-((α * β : ℕ) : ℤ)) * ((qBinom q n α : ℕ) : ℚ) : ℚ) : ℝ) := by
    push_cast
    exact hR
  exact Rat.cast_le.mp hcast

/-- **Full-space product expansion bound (Grassmannian form)**: for a fixed subspace $B \le E$,
$\alpha \le \dim_F E$, and $\dim_F E \le \alpha \dim_F B$, a uniformly random $\alpha$-dimensional
subspace $A \le E$ satisfies $A \cdot B = E$ with probability at least
$1 - |F|^{-(\alpha \dim_F B - \dim_F E)}$. -/
theorem prob_mulSubspace_eq_top_grassmannian [Finite F] [FiniteDimensional F E]
    (B : Submodule F E) {α : ℕ} (hα : α ≤ Module.finrank F E)
    (hn : Module.finrank F E ≤ α * Module.finrank F B) :
    1 - (Nat.card F : ℚ) ^ (-((α * Module.finrank F B - Module.finrank F E : ℕ) : ℤ)) ≤
      (Nat.card {A : Submodule F E // Module.finrank F A = α ∧ mulSubspace A B = ⊤} : ℚ) /
        (qBinom (Nat.card F) (Module.finrank F E) α : ℚ) := by
  classical
  have : Finite E := Module.finite_of_finite F
  set q := Nat.card F
  set n := Module.finrank F E
  set β := Module.finrank F B
  have hq : 1 < q := Finite.one_lt_card
  have hq0 : (0 : ℚ) < q := by exact_mod_cast (by omega : 0 < q)
  have hqB_cast : qBinom (q : ℚ) n α = ((qBinom q n α : ℕ) : ℚ) := by
    simpa using ((Nat.castRingHom ℚ).map_qBinom q n α).symm
  have hqB_pos : (0 : ℚ) < (qBinom (q : ℚ) n α) := by
    rw [hqB_cast]
    exact Nat.cast_pos.mpr (Nat.qBinom_pos q hα)
  have hcomp :
      (Nat.card {A : Submodule F E // Module.finrank F A = α ∧ mulSubspace A B = ⊤} : ℚ) /
        (qBinom (q : ℚ) n α) =
      1 - (Nat.card {A : Submodule F E // Module.finrank F A = α ∧ mulSubspace A B ≠ ⊤} : ℚ) /
        (qBinom (q : ℚ) n α) := by
    rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hqB_pos.ne']
    have hsum :
        Nat.card {A : Submodule F E // Module.finrank F A = α ∧ mulSubspace A B = ⊤} +
        Nat.card {A : Submodule F E // Module.finrank F A = α ∧ mulSubspace A B ≠ ⊤} =
        qBinom q n α := by
      rw [← Nat.card_sum, ← Submodule.natCard_finrank_eq (F := F) (V := E) α]
      refine Nat.card_congr
        { toFun := fun s ↦ match s with
            | Sum.inl ⟨A, hA, _⟩ => ⟨A, hA⟩
            | Sum.inr ⟨A, hA, _⟩ => ⟨A, hA⟩
          invFun := fun ⟨A, hA⟩ ↦
            if h : mulSubspace A B = ⊤ then Sum.inl ⟨A, hA, h⟩ else Sum.inr ⟨A, hA, h⟩
          left_inv := fun s ↦ by
            cases s with
            | inl x => simp [x.2.2]
            | inr x => simp [x.2.2]
          right_inv := fun ⟨A, hA⟩ ↦ by by_cases h : mulSubspace A B = ⊤ <;> simp [h] }
    rw [hqB_cast]
    simpa only [Nat.cast_add] using congrArg (Nat.cast : ℕ → ℚ) hsum
  rw [hcomp, sub_le_sub_iff_left]
  let Bad := {A : Submodule F E // Module.finrank F A = α ∧ mulSubspace A B ≠ ⊤}
  let f : Bad → Σ L : {L : Submodule F E // Module.finrank F L = 1},
      {A : Submodule F E // Module.finrank F A = α ∧
        mulSubspace L.1 B ≤ (Algebra.traceForm F E).orthogonal A} := fun A ↦
    let h := (mulSubspace_ne_top_iff_exists_finrank_one_le_orthogonal A.1 B).mp A.2.2
    ⟨⟨h.choose, h.choose_spec.1⟩, ⟨A.1, A.2.1, h.choose_spec.2⟩⟩
  have hf_inj : Function.Injective f := fun _ _ hxy ↦
    Subtype.ext (congrArg (fun p ↦ p.2.1) hxy)
  have hfib : ∀ L : {L : Submodule F E // Module.finrank F L = 1},
      Nat.card {A : Submodule F E // Module.finrank F A = α ∧
        mulSubspace L.1 B ≤ (Algebra.traceForm F E).orthogonal A} =
      qBinom q (n - β) α := by
    intro ⟨L, hL1⟩
    obtain ⟨y, hy0, hy_span⟩ := finrank_eq_one_iff'.mp hL1
    have hyE0 : (y : E) ≠ 0 := fun h ↦ hy0 (Subtype.ext h)
    have hL_eq : L = Submodule.span F {(y : E)} := Submodule.eq_of_le_of_finrank_eq
      (fun w hw ↦ let ⟨c, hc⟩ := hy_span ⟨w, hw⟩; Submodule.mem_span_singleton.mpr ⟨c,
        congrArg Subtype.val hc⟩)
      (by rw [hL1, finrank_span_singleton hyE0])
    dsimp only
    rw [hL_eq]
    simp only [mulSubspace_span_singleton_left]
    exact natCard_finrank_eq_and_scaledSubspace_le_orthogonal hyE0 hα
  have hunion : Nat.card Bad ≤ qBinom q n 1 * qBinom q (n - β) α := by
    calc Nat.card Bad
        ≤ Nat.card (Σ L : {L : Submodule F E // Module.finrank F L = 1},
            {A : Submodule F E // Module.finrank F A = α ∧
              mulSubspace L.1 B ≤ (Algebra.traceForm F E).orthogonal A}) :=
          Nat.card_le_card_of_injective f hf_inj
      _ = qBinom q (n - β) α * qBinom q n 1 := by
          rw [Nat.card_sigma_of_forall_card_eq hfib, Submodule.natCard_finrank_eq]
      _ = qBinom q n 1 * qBinom q (n - β) α := mul_comm _ _
  have hqB1_le : qBinom q n 1 ≤ q ^ n := by
    have h1 := qBinom_one_right_mul_sub_one q n
    have hqsub : 1 ≤ q - 1 := by omega
    calc qBinom q n 1 ≤ qBinom q n 1 * (q - 1) := Nat.le_mul_of_pos_right _ hqsub
      _ = q ^ n - 1 := h1
      _ ≤ q ^ n := Nat.sub_le _ _
  have hdec := qBinom_sub_le_zpow_mul (by omega : 0 < q) (Submodule.finrank_le B) α
  have hzpow : (q : ℚ) ^ n * (q : ℚ) ^ (-((α * β : ℕ) : ℤ)) =
      (q : ℚ) ^ (-((α * β - n : ℕ) : ℤ)) := by
    rw [← zpow_natCast (q : ℚ) n, ← zpow_add₀ hq0.ne']
    congr 1
    omega
  calc (Nat.card Bad : ℚ) / (qBinom (q : ℚ) n α)
      ≤ ((qBinom q n 1 * qBinom q (n - β) α : ℕ) : ℚ) / (qBinom (q : ℚ) n α) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hunion) hqB_pos.le
    _ ≤ ((q : ℚ) ^ n * ((q : ℚ) ^ (-((α * β : ℕ) : ℤ)) * (qBinom (q : ℚ) n α))) /
          (qBinom (q : ℚ) n α) := by
        refine div_le_div_of_nonneg_right ?_ hqB_pos.le
        rw [Nat.cast_mul, hqB_cast]
        exact mul_le_mul (by exact_mod_cast hqB1_le) hdec (Nat.cast_nonneg _)
          (pow_nonneg hq0.le n)
    _ = (q : ℚ) ^ n * (q : ℚ) ^ (-((α * β : ℕ) : ℤ)) := by
        rw [← mul_assoc, mul_div_cancel_right₀ _ hqB_pos.ne']
    _ = (q : ℚ) ^ (-((α * β - n : ℕ) : ℤ)) := hzpow

/-- **Full-space product expansion bound (tuple form)**: for a fixed subspace $B \le E$,
$\alpha \le \dim_F E$, and $\dim_F E \le \alpha \dim_F B$, a uniformly random $F$-linearly
independent $\alpha$-tuple $a : \mathrm{Fin}\,\alpha \to E$ satisfies
$\mathrm{span}_F(\mathrm{range}\,a) \cdot B = E$ with probability at least
$1 - |F|^{-(\alpha \dim_F B - \dim_F E)}$. -/
theorem prob_mulSubspace_eq_top_of_linearIndependent [Finite F] [FiniteDimensional F E]
    (B : Submodule F E) {α : ℕ} (hα : α ≤ Module.finrank F E)
    (hn : Module.finrank F E ≤ α * Module.finrank F B) :
    1 - (Nat.card F : ℚ) ^ (-((α * Module.finrank F B - Module.finrank F E : ℕ) : ℤ)) ≤
      (Nat.card {a : Fin α → E // LinearIndependent F a ∧
          mulSubspace (Submodule.span F (Set.range a)) B = ⊤} : ℚ) /
        (Nat.card {a : Fin α → E // LinearIndependent F a} : ℚ) := by
  rw [natCard_linearIndependent_div_eq_finrank_div_qBinom hα (fun A ↦ mulSubspace A B = ⊤)]
  exact prob_mulSubspace_eq_top_grassmannian B hα hn

end FullSpaceExpansion

/-! ### 2. Unconstrained random tuples and full subfield expansion -/

section UnconstrainedTuples

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- Reindexing identity: for $\alpha \le n$,
$\prod_{j=0}^{\alpha-1} f(n - j) = \prod_{i=n-\alpha+1}^{n} f(i)$. -/
theorem prod_range_sub_eq_prod_Icc {M : Type*} [CommMonoid M] (f : ℕ → M) {n α : ℕ} (hα : α ≤ n) :
    ∏ j ∈ Finset.range α, f (n - j) = ∏ i ∈ Finset.Icc (n - α + 1) n, f i := by
  refine Finset.prod_bij (fun j _ ↦ n - j) (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ h ↦ ?_)
    (fun i hi ↦ ?_) (fun _ _ ↦ rfl)
  · rw [Finset.mem_range] at hj
    rw [Finset.mem_Icc]
    omega
  · rw [Finset.mem_range] at hj₁ hj₂
    omega
  · rw [Finset.mem_Icc] at hi
    refine ⟨n - i, Finset.mem_range.mpr (by omega), by omega⟩

/-- The probability that a uniformly random $\alpha$-tuple in $E^\alpha$ is $F$-linearly
independent equals $\prod_{j=0}^{\alpha-1} (1 - |F|^{-(n-j)})$. -/
theorem prob_linearIndependent_tuple_eq_prod_range [Finite F] [FiniteDimensional F E] {α : ℕ}
    (hα : α ≤ Module.finrank F E) :
    (Nat.card {a : Fin α → E // LinearIndependent F a} : ℚ) /
        ((Nat.card F ^ Module.finrank F E : ℕ) ^ α : ℚ) =
      ∏ j ∈ Finset.range α, (1 - (Nat.card F : ℚ)⁻¹ ^ (Module.finrank F E - j)) := by
  set q := Nat.card F
  set n := Module.finrank F E
  have hq0 : (0 : ℚ) < q := by exact_mod_cast (Nat.card_pos (α := F))
  have hqn0 : (q : ℚ) ^ n ≠ 0 := pow_ne_zero n hq0.ne'
  have hden : ((q : ℚ) ^ n) ^ α = ∏ _j ∈ Finset.range α, (q : ℚ) ^ n := by
    rw [Finset.prod_const, Finset.card_range]
  rw [natCard_linearIndependent, Fin.prod_univ_eq_prod_range (fun j ↦ q ^ n - q ^ j),
    Nat.cast_prod, Nat.cast_pow, hden, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hj_lt : j < n := lt_of_lt_of_le (Finset.mem_range.mp hj) hα
  have hle : q ^ j ≤ q ^ n :=
    Nat.pow_le_pow_right (by exact_mod_cast Nat.card_pos (α := F)) hj_lt.le
  rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_pow, sub_div, div_self hqn0,
    inv_pow, div_eq_mul_inv]
  congr 1
  have hadd : j + (n - j) = n := Nat.add_sub_of_le hj_lt.le
  nth_rw 1 [← hadd]
  rw [pow_add, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero j hq0.ne'), one_mul]

/-- The probability that a uniformly random $\alpha$-tuple in $E^\alpha$ is $F$-linearly
independent equals $\prod_{i=n-\alpha+1}^{n} (1 - |F|^{-i})$. -/
theorem prob_linearIndependent_tuple_eq_prod_Icc [Finite F] [FiniteDimensional F E] {α : ℕ}
    (hα : α ≤ Module.finrank F E) :
    (Nat.card {a : Fin α → E // LinearIndependent F a} : ℚ) / (Nat.card (Fin α → E) : ℚ) =
      ∏ i ∈ Finset.Icc (Module.finrank F E - α + 1) (Module.finrank F E),
        (1 - (Nat.card F : ℚ) ^ (-(i : ℤ))) := by
  have hden : Nat.card (Fin α → E) = (Nat.card F ^ Module.finrank F E) ^ α := by
    rw [Nat.card_fun, Nat.card_fin, natCard_space_eq_pow (F := F) (V := E)]
  rw [hden, Nat.cast_pow, prob_linearIndependent_tuple_eq_prod_range hα,
    prod_range_sub_eq_prod_Icc (fun i ↦ 1 - (Nat.card F : ℚ)⁻¹ ^ i) hα]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [zpow_neg, zpow_natCast, inv_pow]

/-- The fraction of $F$-linearly independent tuples among $(E^\times)^\alpha$ is at least
$\prod_{i=n-\alpha+1}^{n} (1 - |F|^{-i})$. -/
theorem prob_linearIndependent_nonzero_tuple_ge [Finite F] [FiniteDimensional F E] {α : ℕ}
    (hα : α ≤ Module.finrank F E) :
    ∏ i ∈ Finset.Icc (Module.finrank F E - α + 1) (Module.finrank F E),
        (1 - (Nat.card F : ℚ) ^ (-(i : ℤ))) ≤
      (Nat.card {a : Fin α → {x : E // x ≠ 0} //
          LinearIndependent F (fun j ↦ (a j : E))} : ℚ) /
        (Nat.card (Fin α → {x : E // x ≠ 0}) : ℚ) := by
  have : Finite E := Module.finite_of_finite F
  let e : {a : Fin α → {x : E // x ≠ 0} // LinearIndependent F (fun j ↦ (a j : E))} ≃
      {a : Fin α → E // LinearIndependent F a} :=
    { toFun := fun ⟨a, ha⟩ ↦ ⟨fun j ↦ (a j : E), ha⟩
      invFun := fun ⟨a, ha⟩ ↦ ⟨fun j ↦ ⟨a j, ha.ne_zero j⟩, ha⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Nat.card_congr e, ← prob_linearIndependent_tuple_eq_prod_Icc (F := F) (E := E) hα]
  have hne_pos : 0 < Nat.card (Fin α → {x : E // x ≠ 0}) := by
    have : Nonempty {x : E // x ≠ 0} := ⟨⟨1, one_ne_zero⟩⟩
    exact Nat.card_pos
  have hle : Nat.card (Fin α → {x : E // x ≠ 0}) ≤ Nat.card (Fin α → E) :=
    Nat.card_le_card_of_injective (fun a j ↦ (a j : E))
      (fun _ _ h ↦ funext fun j ↦ Subtype.ext (congrFun h j))
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by exact_mod_cast hne_pos)
    (by exact_mod_cast hle)

private lemma prod_one_sub_zpow_nonneg {q : ℕ} (hq : 1 < q) (n α : ℕ) :
    0 ≤ ∏ i ∈ Finset.Icc (n - α + 1) n, (1 - (q : ℚ) ^ (-(i : ℤ))) := by
  refine Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr ?_
  rw [zpow_neg, zpow_natCast]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ q)))

/-- **Full-space product expansion bound over $(E^\times)^\alpha$**: for a fixed subspace
$B \le E$, $\alpha \le \dim_F E$, and $\dim_F E \le \alpha \dim_F B$, choosing $a_1, \dots,
a_\alpha \in E^\times$ uniformly at random yields $\mathrm{span}_F\{a_1, \dots, a_\alpha\} \cdot
B = E$ with probability at least
$(1 - |F|^{-(\alpha \dim_F B - \dim_F E)}) \prod_{i=n-\alpha+1}^{n} (1 - |F|^{-i})$. -/
theorem prob_mulSubspace_eq_top_nonzero_tuple [Finite F] [FiniteDimensional F E]
    (B : Submodule F E) {α : ℕ} (hα : α ≤ Module.finrank F E)
    (hn : Module.finrank F E ≤ α * Module.finrank F B) :
    (1 - (Nat.card F : ℚ) ^ (-((α * Module.finrank F B - Module.finrank F E : ℕ) : ℤ))) *
        (∏ i ∈ Finset.Icc (Module.finrank F E - α + 1) (Module.finrank F E),
          (1 - (Nat.card F : ℚ) ^ (-(i : ℤ)))) ≤
      (Nat.card {a : Fin α → {x : E // x ≠ 0} //
          mulSubspace (Submodule.span F (Set.range (fun j ↦ (a j : E)))) B = ⊤} : ℚ) /
        (Nat.card (Fin α → {x : E // x ≠ 0}) : ℚ) := by
  have : Finite E := Module.finite_of_finite F
  have : Nonempty {x : E // x ≠ 0} := ⟨⟨1, one_ne_zero⟩⟩
  have hden_pos : (0 : ℚ) < (Nat.card (Fin α → {x : E // x ≠ 0}) : ℚ) := by
    exact_mod_cast Nat.card_pos (α := Fin α → {x : E // x ≠ 0})
  have hLI_pos : (0 : ℚ) < (Nat.card {a : Fin α → E // LinearIndependent F a} : ℚ) := by
    exact_mod_cast natCard_linearIndependent_pos (F := F) (V := E) hα
  let e1 : {a : Fin α → {x : E // x ≠ 0} // LinearIndependent F (fun j ↦ (a j : E)) ∧
        mulSubspace (Submodule.span F (Set.range (fun j ↦ (a j : E)))) B = ⊤} ≃
      {a : Fin α → E // LinearIndependent F a ∧
        mulSubspace (Submodule.span F (Set.range a)) B = ⊤} :=
    { toFun := fun ⟨a, ha, htop⟩ ↦ ⟨fun j ↦ (a j : E), ha, htop⟩
      invFun := fun ⟨a, ha, htop⟩ ↦ ⟨fun j ↦ ⟨a j, ha.ne_zero j⟩, ha, htop⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  let e2 : {a : Fin α → {x : E // x ≠ 0} // LinearIndependent F (fun j ↦ (a j : E))} ≃
      {a : Fin α → E // LinearIndependent F a} :=
    { toFun := fun ⟨a, ha⟩ ↦ ⟨fun j ↦ (a j : E), ha⟩
      invFun := fun ⟨a, ha⟩ ↦ ⟨fun j ↦ ⟨a j, ha.ne_zero j⟩, ha⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hmono : Nat.card {a : Fin α → E // LinearIndependent F a ∧
        mulSubspace (Submodule.span F (Set.range a)) B = ⊤} ≤
      Nat.card {a : Fin α → {x : E // x ≠ 0} //
        mulSubspace (Submodule.span F (Set.range (fun j ↦ (a j : E)))) B = ⊤} := by
    rw [← Nat.card_congr e1]
    exact Nat.card_le_card_of_injective (fun x ↦ ⟨x.1, x.2.2⟩)
      (by rintro ⟨a₁, _, _⟩ ⟨a₂, _, _⟩ h; cases h; rfl)
  have h1 := prob_mulSubspace_eq_top_of_linearIndependent B hα hn
  have h2 := prob_linearIndependent_nonzero_tuple_ge (F := F) (E := E) hα
  rw [Nat.card_congr e2] at h2
  have hq : 1 < Nat.card F := Finite.one_lt_card
  have h1_nn : 0 ≤ 1 - (Nat.card F : ℚ) ^
      (-((α * Module.finrank F B - Module.finrank F E : ℕ) : ℤ)) := by
    rw [sub_nonneg, zpow_neg, zpow_natCast]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ Nat.card F)))
  have h2_nn := prod_one_sub_zpow_nonneg hq (Module.finrank F E) α
  calc (1 - (Nat.card F : ℚ) ^ (-((α * Module.finrank F B - Module.finrank F E : ℕ) : ℤ))) *
          (∏ i ∈ Finset.Icc (Module.finrank F E - α + 1) (Module.finrank F E),
            (1 - (Nat.card F : ℚ) ^ (-(i : ℤ))))
      ≤ ((Nat.card {a : Fin α → E // LinearIndependent F a ∧
            mulSubspace (Submodule.span F (Set.range a)) B = ⊤} : ℚ) /
          (Nat.card {a : Fin α → E // LinearIndependent F a} : ℚ)) *
        ((Nat.card {a : Fin α → E // LinearIndependent F a} : ℚ) /
          (Nat.card (Fin α → {x : E // x ≠ 0}) : ℚ)) :=
        mul_le_mul h1 h2 h2_nn (le_trans h1_nn h1)
    _ = (Nat.card {a : Fin α → E // LinearIndependent F a ∧
            mulSubspace (Submodule.span F (Set.range a)) B = ⊤} : ℚ) /
          (Nat.card (Fin α → {x : E // x ≠ 0}) : ℚ) := by
        rw [div_mul_div_cancel₀ hLI_pos.ne']
    _ ≤ (Nat.card {a : Fin α → {x : E // x ≠ 0} //
            mulSubspace (Submodule.span F (Set.range (fun j ↦ (a j : E)))) B = ⊤} : ℚ) /
          (Nat.card (Fin α → {x : E // x ≠ 0}) : ℚ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hmono) hden_pos.le

/-- **Full-space product expansion bound over $E^\alpha$**: for a fixed subspace $B \le E$,
$\alpha \le \dim_F E$, and $\dim_F E \le \alpha \dim_F B$, choosing $a_1, \dots, a_\alpha \in E$
uniformly at random yields $\mathrm{span}_F\{a_1, \dots, a_\alpha\} \cdot B = E$ with probability
at least $(1 - |F|^{-(\alpha \dim_F B - \dim_F E)}) \prod_{i=n-\alpha+1}^{n} (1 - |F|^{-i})$. -/
theorem prob_mulSubspace_eq_top_tuple [Finite F] [FiniteDimensional F E]
    (B : Submodule F E) {α : ℕ} (hα : α ≤ Module.finrank F E)
    (hn : Module.finrank F E ≤ α * Module.finrank F B) :
    (1 - (Nat.card F : ℚ) ^ (-((α * Module.finrank F B - Module.finrank F E : ℕ) : ℤ))) *
        (∏ i ∈ Finset.Icc (Module.finrank F E - α + 1) (Module.finrank F E),
          (1 - (Nat.card F : ℚ) ^ (-(i : ℤ)))) ≤
      (Nat.card {a : Fin α → E //
          mulSubspace (Submodule.span F (Set.range a)) B = ⊤} : ℚ) /
        (Nat.card (Fin α → E) : ℚ) := by
  have : Finite E := Module.finite_of_finite F
  have hden_pos : (0 : ℚ) < (Nat.card (Fin α → E) : ℚ) := by
    exact_mod_cast Nat.card_pos (α := Fin α → E)
  have hLI_pos : (0 : ℚ) < (Nat.card {a : Fin α → E // LinearIndependent F a} : ℚ) := by
    exact_mod_cast natCard_linearIndependent_pos (F := F) (V := E) hα
  have hmono : Nat.card {a : Fin α → E // LinearIndependent F a ∧
        mulSubspace (Submodule.span F (Set.range a)) B = ⊤} ≤
      Nat.card {a : Fin α → E // mulSubspace (Submodule.span F (Set.range a)) B = ⊤} :=
    Nat.card_le_card_of_injective (fun x ↦ ⟨x.1, x.2.2⟩)
      (by rintro ⟨a₁, _, _⟩ ⟨a₂, _, _⟩ h; cases h; rfl)
  have h1 := prob_mulSubspace_eq_top_of_linearIndependent B hα hn
  have h2 := (prob_linearIndependent_tuple_eq_prod_Icc (F := F) (E := E) hα).symm
  have h2_nn := prod_one_sub_zpow_nonneg (Finite.one_lt_card (α := F)) (Module.finrank F E) α
  calc (1 - (Nat.card F : ℚ) ^ (-((α * Module.finrank F B - Module.finrank F E : ℕ) : ℤ))) *
          (∏ i ∈ Finset.Icc (Module.finrank F E - α + 1) (Module.finrank F E),
            (1 - (Nat.card F : ℚ) ^ (-(i : ℤ))))
      ≤ ((Nat.card {a : Fin α → E // LinearIndependent F a ∧
            mulSubspace (Submodule.span F (Set.range a)) B = ⊤} : ℚ) /
          (Nat.card {a : Fin α → E // LinearIndependent F a} : ℚ)) *
        ((Nat.card {a : Fin α → E // LinearIndependent F a} : ℚ) /
          (Nat.card (Fin α → E) : ℚ)) := by
        rw [← h2]; exact mul_le_mul_of_nonneg_right h1 h2_nn
    _ = (Nat.card {a : Fin α → E // LinearIndependent F a ∧
            mulSubspace (Submodule.span F (Set.range a)) B = ⊤} : ℚ) /
          (Nat.card (Fin α → E) : ℚ) := by
        rw [div_mul_div_cancel₀ hLI_pos.ne']
    _ ≤ (Nat.card {a : Fin α → E //
            mulSubspace (Submodule.span F (Set.range a)) B = ⊤} : ℚ) /
          (Nat.card (Fin α → E) : ℚ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hmono) hden_pos.le

/-- **Full subfield expansion bound over $(K^\times)^s$**: for an intermediate field $K$ of
$E / F$, $c \in E^\times$, $U \le c K$, $s \le \dim_F K$, and $\dim_F K \le s \dim_F U$, choosing
$x_1, \dots, x_s \in K^\times$ uniformly at random yields $f_{\mathrm{exp}}(U, x) = c K$ with
probability at least
$(1 - |F|^{-(s \dim_F U - \dim_F K)}) \prod_{i=k-s+1}^{k} (1 - |F|^{-i})$. -/
theorem prob_expandSubspace_eq_scaledSubspace_nonzero_tuple [Finite F] [FiniteDimensional F E]
    {K : IntermediateField F E} {c : E} (hc : c ≠ 0) {U : Submodule F E}
    (hU : U ≤ scaledSubspace F c K.toSubmodule) {s : ℕ} (hs : s ≤ Module.finrank F K)
    (hk : Module.finrank F K ≤ s * Module.finrank F U) :
    (1 - (Nat.card F : ℚ) ^ (-((s * Module.finrank F U - Module.finrank F K : ℕ) : ℤ))) *
        (∏ i ∈ Finset.Icc (Module.finrank F K - s + 1) (Module.finrank F K),
          (1 - (Nat.card F : ℚ) ^ (-(i : ℤ)))) ≤
      (Nat.card {x : Fin s → {z : K // z ≠ 0} //
          expandSubspace F U (fun j ↦ ((x j : K) : E)) =
            scaledSubspace F c K.toSubmodule} : ℚ) /
        (Nat.card (Fin s → {z : K // z ≠ 0}) : ℚ) := by
  set UK := subfieldTransfer (K := K) c U
  have hdimUK : Module.finrank F UK = Module.finrank F U := finrank_subfieldTransfer hc hU
  have heq :
      Nat.card {x : Fin s → {z : K // z ≠ 0} //
          expandSubspace F U (fun j ↦ ((x j : K) : E)) = scaledSubspace F c K.toSubmodule} =
      Nat.card {x : Fin s → {z : K // z ≠ 0} //
          mulSubspace (Submodule.span F (Set.range (fun j ↦ (x j : K)))) UK = ⊤} := by
    refine Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ ?_)
    have hle : expandSubspace F U (fun j ↦ ((x j : K) : E)) ≤ scaledSubspace F c K.toSubmodule :=
      expandSubspace_le_scaledSubspace_toSubmodule hU (fun j ↦ (x j).1.2)
    have hfin : Module.finrank F (expandSubspace F U (fun j ↦ ((x j : K) : E))) =
        Module.finrank F (mulSubspace (Submodule.span F (Set.range (fun j ↦ (x j : K)))) UK) := by
      rw [finrank_mulSubspace_subfieldTransfer hc hU, ← expandSubspace_eq_mulSubspace_map_span]
    constructor
    · intro hfull
      refine Submodule.eq_top_of_finrank_eq ?_
      rw [← hfin, hfull, finrank_scaledSubspace_toSubmodule hc]
    · intro htop
      refine Submodule.eq_of_le_of_finrank_eq hle ?_
      rw [hfin, htop, finrank_top, finrank_scaledSubspace_toSubmodule hc]
  rw [heq]
  simpa only [hdimUK] using
    prob_mulSubspace_eq_top_nonzero_tuple (F := F) (E := K) UK hs (hdimUK.symm ▸ hk)

end UnconstrainedTuples

end Papers.arxiv_2607_16890
