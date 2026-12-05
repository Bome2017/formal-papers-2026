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

public import Papers.arxiv_2607_16890.SubspaceReduction
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.PrimitiveElement

/-!
# Subfield Span, Subfield Core, and Extraction of Large Subfield-Linear Subspaces

Formalization of the $K$-span $\mathrm{span}_K(V)$ and $K$-core $\mathrm{Core}_K(V)$,
extraction of $\mathrm{span}_K(V)$ via expansion and of $\mathrm{Core}_K(V)$ via reduction,
and the iterated Grassmann bound establishing the existence of large $K$-linear subspaces inside
high-dimensional $F$-subspaces from Ermes Franch, Chunlei Li, and Angelica Piccirillo, *"Decoding
Desarguesian spread codes beyond half minimum distance"* (`arXiv:2607.16890v1`).

## Main declarations

* `subfieldSpan`, `subfieldSpan_def`, `mem_subfieldSpan_iff`, `le_subfieldSpan`,
  `subfieldSpan_le_iff`, `subfieldSpan_eq_sInf`, `subfieldSpan_unique`,
  `subfieldCore`, `subfieldCore_def`, `mem_subfieldCore_iff`, `subfieldCore_le`,
  `mul_mem_subfieldCore`, `subfieldCoreK`, `mem_subfieldCoreK_iff`,
  `restrictScalars_subfieldCoreK`, `le_subfieldCore_iff`, `le_subfieldCoreK_iff`,
  `subfieldCoreK_eq_sSup`, `subfieldCoreK_unique`, `subfieldCore_le_reduceSubspace`.
* `expandSubspace_eq_subfieldSpan`, `le_expandSubspace_of_span_eq`,
  `not_le_expandSubspace_singleton`.
* `reduceSubspace_pow_eq_subfieldCore`, `span_inv_pow_eq_toSubmodule`,
  `reduceSubspace_eq_subfieldCore`, `reduceSubspace_eq_subfieldCore_of_comp`.
* `finrank_iInf_ge_sub_mul`, `exists_submodule_K_le_and_finrank_ge_of_pow_span`,
  `exists_submodule_K_le_and_finrank_ge`.

## Source correspondence

* `Decoding.tex`:
  * Definition 7 (lines 167–171): `subfieldSpan`, `subfieldCore`, `subfieldCoreK`, and
    lattice/uniqueness characterizations.
  * Lemma 1 (`\label{lm:exp_to_Fqk_linear}`, lines 176–190):
    `expandSubspace_eq_subfieldSpan`, `le_expandSubspace_of_span_eq`,
    `not_le_expandSubspace_singleton`.
  * Lemma 2 (`\label{lm:random_red_to_Fqk_linear}`, lines 207–242):
    `reduceSubspace_pow_eq_subfieldCore`, `span_inv_pow_eq_toSubmodule`,
    `reduceSubspace_eq_subfieldCore`.
  * Puncturing and extension remark (lines 276–278):
    `reduceSubspace_eq_subfieldCore_of_comp`.
  * Equation (5) (`\label{eq: Grass iter}`, lines 324–327): `finrank_iInf_ge_sub_mul`.
  * Proposition 2 (`\label{prop:Fqk_minimal_space}`, lines 328–341):
    `exists_submodule_K_le_and_finrank_ge_of_pow_span`,
    `exists_submodule_K_le_and_finrank_ge`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_16890

open SubspaceCode

/-! ### 1. Subfield span and subfield core -/

section SubfieldSpanAndCore

variable {F E ι : Type*} [Field F] [Field E] [Algebra F E]

/-- The $K$-span $\mathrm{span}_K(V)$ of an $F$-subspace $V \le E$: the smallest $K$-subspace of
$E$ containing $V$. -/
def subfieldSpan (K : IntermediateField F E) (V : Submodule F E) : Submodule K E :=
  Submodule.span K (V : Set E)

/-- Definitional expansion of `subfieldSpan`. -/
lemma subfieldSpan_def (K : IntermediateField F E) (V : Submodule F E) :
    subfieldSpan K V = Submodule.span K (V : Set E) := by
  rfl

/-- Membership characterization for `subfieldSpan`. -/
@[simp, grind =] lemma mem_subfieldSpan_iff {K : IntermediateField F E} {V : Submodule F E}
    {x : E} :
    x ∈ subfieldSpan K V ↔ x ∈ Submodule.span K (V : Set E) := by
  rfl

/-- Every $F$-subspace $V$ is contained in its $K$-span. -/
lemma le_subfieldSpan (K : IntermediateField F E) (V : Submodule F E) :
    V ≤ (subfieldSpan K V).restrictScalars F :=
  fun _ hv ↦ Submodule.subset_span hv

/-- Universal property of `subfieldSpan`: $\mathrm{span}_K(V) \le W$ if and only if $V \le W$ as
$F$-subspaces. -/
lemma subfieldSpan_le_iff {K : IntermediateField F E} {V : Submodule F E} {W : Submodule K E} :
    subfieldSpan K V ≤ W ↔ V ≤ W.restrictScalars F := by
  rw [subfieldSpan_def, Submodule.span_le]
  rfl

/-- `subfieldSpan K V` is the infimum of all $K$-subspaces containing $V$. -/
lemma subfieldSpan_eq_sInf (K : IntermediateField F E) (V : Submodule F E) :
    subfieldSpan K V = sInf {W : Submodule K E | V ≤ W.restrictScalars F} :=
  le_antisymm (le_sInf fun _ hW ↦ subfieldSpan_le_iff.mpr hW) (sInf_le (le_subfieldSpan K V))

/-- Uniqueness of the smallest $K$-subspace containing $V$. -/
lemma subfieldSpan_unique {K : IntermediateField F E} {V : Submodule F E} {W : Submodule K E}
    (hVW : V ≤ W.restrictScalars F)
    (hmin : ∀ W' : Submodule K E, V ≤ W'.restrictScalars F → W ≤ W') :
    W = subfieldSpan K V :=
  le_antisymm (hmin (subfieldSpan K V) (le_subfieldSpan K V)) (subfieldSpan_le_iff.mpr hVW)

/-- The $K$-core $\mathrm{Core}_K(V) = \bigcap_{b \in K^\times} b V$ of an $F$-subspace
$V \le E$, viewed as an $F$-subspace. -/
def subfieldCore (K : IntermediateField F E) (V : Submodule F E) : Submodule F E :=
  ⨅ (b : E) (_ : b ≠ 0 ∧ b ∈ K), scaledSubspace F b V

/-- Definitional expansion of `subfieldCore`. -/
lemma subfieldCore_def (K : IntermediateField F E) (V : Submodule F E) :
    subfieldCore K V = ⨅ (b : E) (_ : b ≠ 0 ∧ b ∈ K), scaledSubspace F b V := by
  rfl

/-- Membership characterization for `subfieldCore`: $x \in \mathrm{Core}_K(V)$ if and only if
$x \in b V$ for every nonzero $b \in K$. -/
@[simp, grind =] lemma mem_subfieldCore_iff {K : IntermediateField F E} {V : Submodule F E}
    {x : E} :
    x ∈ subfieldCore K V ↔ ∀ b : E, b ≠ 0 → b ∈ K → x ∈ scaledSubspace F b V := by
  simp only [subfieldCore_def, Submodule.mem_iInf, and_imp]

/-- The $K$-core of $V$ is contained in $V$. -/
lemma subfieldCore_le (K : IntermediateField F E) (V : Submodule F E) :
    subfieldCore K V ≤ V := by
  intro x hx
  simpa using mem_subfieldCore_iff.mp hx 1 one_ne_zero K.one_mem

/-- The $K$-core of $V$ is closed under multiplication by elements of $K$. -/
lemma mul_mem_subfieldCore {K : IntermediateField F E} {V : Submodule F E} {x w : E}
    (hx : x ∈ K) (hw : w ∈ subfieldCore K V) :
    x * w ∈ subfieldCore K V := by
  by_cases hx0 : x = 0
  · simp [hx0]
  · rw [mem_subfieldCore_iff]
    intro b hb0 hbK
    rw [mem_scaledSubspace_iff_inv_mul hb0]
    have hxb0 : x⁻¹ * b ≠ 0 := mul_ne_zero (inv_ne_zero hx0) hb0
    have hxbK : x⁻¹ * b ∈ K := K.mul_mem (K.inv_mem hx) hbK
    have hmem := (mem_scaledSubspace_iff_inv_mul hxb0).mp (mem_subfieldCore_iff.mp hw _ hxb0 hxbK)
    have heq : (x⁻¹ * b)⁻¹ * w = b⁻¹ * (x * w) := by
      rw [mul_inv_rev, inv_inv, mul_assoc]
    rwa [← heq]

/-- The $K$-core of $V$ equipped with its canonical $K$-subspace structure. -/
def subfieldCoreK (K : IntermediateField F E) (V : Submodule F E) : Submodule K E where
  carrier := subfieldCore K V
  add_mem' := (subfieldCore K V).add_mem
  zero_mem' := (subfieldCore K V).zero_mem
  smul_mem' c _ hx := mul_mem_subfieldCore c.2 hx

/-- Membership in `subfieldCoreK` agrees with membership in `subfieldCore`. -/
@[simp, grind =] lemma mem_subfieldCoreK_iff {K : IntermediateField F E} {V : Submodule F E}
    {x : E} :
    x ∈ subfieldCoreK K V ↔ x ∈ subfieldCore K V := by
  rfl

/-- Restricting scalars of `subfieldCoreK K V` to $F$ recovers `subfieldCore K V`. -/
@[simp, grind =] lemma restrictScalars_subfieldCoreK (K : IntermediateField F E)
    (V : Submodule F E) :
    (subfieldCoreK K V).restrictScalars F = subfieldCore K V := by
  ext x
  rfl

/-- Universal property of `subfieldCore`: a $K$-subspace $W$ is contained in $\mathrm{Core}_K(V)$
if and only if $W \le V$ as $F$-subspaces. -/
lemma le_subfieldCore_iff {K : IntermediateField F E} {V : Submodule F E} {W : Submodule K E} :
    W.restrictScalars F ≤ subfieldCore K V ↔ W.restrictScalars F ≤ V := by
  constructor
  · exact fun h ↦ h.trans (subfieldCore_le K V)
  · intro h x hx
    rw [mem_subfieldCore_iff]
    intro b hb0 hbK
    rw [mem_scaledSubspace_iff_inv_mul hb0]
    exact h (W.smul_mem ⟨b⁻¹, K.inv_mem hbK⟩ hx)

/-- Universal property of `subfieldCoreK` in the lattice of $K$-subspaces. -/
lemma le_subfieldCoreK_iff {K : IntermediateField F E} {V : Submodule F E} {W : Submodule K E} :
    W ≤ subfieldCoreK K V ↔ W.restrictScalars F ≤ V :=
  le_subfieldCore_iff

/-- `subfieldCoreK K V` is the supremum of all $K$-subspaces contained in $V$. -/
lemma subfieldCoreK_eq_sSup (K : IntermediateField F E) (V : Submodule F E) :
    subfieldCoreK K V = sSup {W : Submodule K E | W.restrictScalars F ≤ V} :=
  le_antisymm (le_sSup (subfieldCore_le K V)) (sSup_le fun _ hW ↦ le_subfieldCoreK_iff.mpr hW)

/-- Uniqueness of the largest $K$-subspace contained in $V$. -/
lemma subfieldCoreK_unique {K : IntermediateField F E} {V : Submodule F E} {W : Submodule K E}
    (hWV : W.restrictScalars F ≤ V)
    (hmax : ∀ W' : Submodule K E, W'.restrictScalars F ≤ V → W' ≤ W) :
    W = subfieldCoreK K V :=
  le_antisymm (le_subfieldCoreK_iff.mpr hWV)
    (hmax (subfieldCoreK K V) (subfieldCore_le K V))

/-- For any family of nonzero elements of $K$, the $K$-core of $V$ is contained in the reduced
subspace $f_{\mathrm{red}}(V, b)$. -/
lemma subfieldCore_le_reduceSubspace {K : IntermediateField F E} (V : Submodule F E)
    {b : ι → E} (hb : ∀ i, b i ∈ K ∧ b i ≠ 0) :
    subfieldCore K V ≤ reduceSubspace F V b := by
  intro x hx
  rw [mem_reduceSubspace_iff]
  intro i
  exact mem_subfieldCore_iff.mp hx (b i) (hb i).2 (hb i).1

end SubfieldSpanAndCore

/-! ### 2. Expansion by a generating family of $K$ equals the $K$-span -/

section ExpansionToSubfieldSpan

variable {F E ι : Type*} [Field F] [Field E] [Algebra F E]

/-- If the $F$-span of $b : \iota \to E$ equals $K$, then the expansion $f_{\mathrm{exp}}(V, b)$
equals the $K$-span $\mathrm{span}_K(V)$. -/
theorem expandSubspace_eq_subfieldSpan {K : IntermediateField F E} (V : Submodule F E)
    {b : ι → E} (hb : Submodule.span F (Set.range b) = K.toSubmodule) :
    expandSubspace F V b = (subfieldSpan K V).restrictScalars F := by
  rw [expandSubspace_eq_mulSubspace_span, hb]
  refine le_antisymm ?_ ?_
  · refine mulSubspace_le_iff.mpr fun v hv k hk ↦ ?_
    rw [Submodule.restrictScalars_mem, mem_subfieldSpan_iff, mul_comm]
    exact Submodule.smul_mem _ (⟨k, hk⟩ : K) (Submodule.subset_span hv)
  · let W : Submodule K E :=
      { carrier := mulSubspace V K.toSubmodule
        add_mem' := (mulSubspace V K.toSubmodule).add_mem
        zero_mem' := (mulSubspace V K.toSubmodule).zero_mem
        smul_mem' := fun c _ hx ↦ by
          have hle : mulSubspace V K.toSubmodule ≤
              (mulSubspace V K.toSubmodule).comap (LinearMap.mulLeft F (c : E)) :=
            mulSubspace_le_iff.mpr fun v hv k hk ↦ by
              refine Submodule.mem_comap.mpr ?_
              have hmul : (c : E) * (v * k) = v * ((c : E) * k) := by ring
              rw [LinearMap.mulLeft_apply, hmul]
              exact mul_mem_mulSubspace hv (K.mul_mem c.2 hk)
          exact hle hx }
    have hVW : V ≤ W.restrictScalars F := fun v hv ↦ by
      change v ∈ mulSubspace V K.toSubmodule
      have h1 : (1 : E) ∈ K.toSubmodule := K.one_mem
      simpa [mul_one] using mul_mem_mulSubspace (U := V) (X := K.toSubmodule) hv h1
    exact subfieldSpan_le_iff.mpr hVW

/-- If the $F$-span of $b : \iota \to E$ equals $K$, then $V \le f_{\mathrm{exp}}(V, b)$. -/
lemma le_expandSubspace_of_span_eq {K : IntermediateField F E} (V : Submodule F E)
    {b : ι → E} (hb : Submodule.span F (Set.range b) = K.toSubmodule) :
    V ≤ expandSubspace F V b := by
  rw [expandSubspace_eq_subfieldSpan V hb]
  exact le_subfieldSpan K V

/-- Without a spanning family of $K$, the inclusion $V \le f_{\mathrm{exp}}(V, b)$ can fail: for
any $\alpha \notin F$, the line $F \cdot 1$ is not contained in $f_{\mathrm{exp}}(F \cdot 1,
(\alpha))$. -/
theorem not_le_expandSubspace_singleton {α : E} (hα : α ∉ Set.range (algebraMap F E)) :
    ¬ (Submodule.span F {(1 : E)} ≤ expandSubspace F (Submodule.span F {(1 : E)}) ![α]) := by
  intro hle
  have h1 : (1 : E) ∈ expandSubspace F (Submodule.span F {(1 : E)}) ![α] :=
    hle (Submodule.subset_span rfl)
  rw [expandSubspace_def, iSup_unique] at h1
  rcases mem_scaledSubspace_iff.mp h1 with ⟨w, hw, hw1⟩
  rcases Submodule.mem_span_singleton.mp hw with ⟨c, rfl⟩
  have hca : algebraMap F E c * α = 1 := by
    simpa [Algebra.smul_def, mul_comm] using hw1
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hca
  apply hα
  refine ⟨c⁻¹, ?_⟩
  calc algebraMap F E c⁻¹ = (algebraMap F E c)⁻¹ := map_inv₀ _ c
    _ = (algebraMap F E c)⁻¹ * (algebraMap F E c * α) := by rw [hca, mul_one]
    _ = α := inv_mul_cancel_left₀ ((map_ne_zero _).mpr hc0) α

end ExpansionToSubfieldSpan

/-! ### 3. Reduction to the $K$-core -/

section ReductionToCore

variable {F E ι κ : Type*} [Field F] [Field E] [Algebra F E]

/-- Reduction along a polynomial spanning family $(1, \alpha, \ldots, \alpha^{k - 1})$ of $K / F$
with $\alpha \neq 0$ extracts the $K$-core $\mathrm{Core}_K(V)$. -/
theorem reduceSubspace_pow_eq_subfieldCore {K : IntermediateField F E} (V : Submodule F E)
    {k : ℕ} {α : E} (hαK : α ∈ K) (hα0 : α ≠ 0)
    (hspan : Submodule.span F (Set.range (fun i : Fin k ↦ α ^ (i : ℕ))) = K.toSubmodule) :
    reduceSubspace F V (fun i : Fin k ↦ α ^ (i : ℕ)) = subfieldCore K V := by
  have hk : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    subst hk0
    have h1 : (1 : E) ∈ Submodule.span F (Set.range (fun i : Fin 0 ↦ α ^ (i : ℕ))) := by
      rw [hspan]; exact K.one_mem
    simp at h1
  set W := reduceSubspace F V (fun i : Fin k ↦ α ^ (i : ℕ))
  refine le_antisymm ?_
    (subfieldCore_le_reduceSubspace V fun i ↦ ⟨K.toSubalgebra.pow_mem hαK i.1, pow_ne_zero i.1 hα0⟩)
  have hWV : W ≤ V := by
    simpa using reduceSubspace_le V (fun i : Fin k ↦ α ^ (i : ℕ)) ⟨0, hk⟩
  have hmulα : ∀ w ∈ W, α * w ∈ W := by
    intro w hw
    rw [mem_reduceSubspace_iff] at hw ⊢
    intro j
    by_cases hj : j.1 = 0
    · rw [hj, pow_zero, scaledSubspace_one]
      have hαk : α ^ k ∈ Submodule.span F (Set.range (fun i : Fin k ↦ α ^ (i : ℕ))) := by
        rw [hspan]; exact K.toSubalgebra.pow_mem hαK k
      rw [Submodule.mem_span_range_iff_exists_fun] at hαk
      rcases hαk with ⟨c, hc⟩
      rcases mem_scaledSubspace_iff.mp (hw ⟨k - 1, by omega⟩) with ⟨v, hv, hvw⟩
      have hstep : α * w = ∑ i : Fin k, c i • (α ^ (i : ℕ) * v) := by
        calc α * w = α * (α ^ (k - 1) * v) := by rw [← hvw]
          _ = α ^ k * v := by rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hk]
          _ = (∑ i : Fin k, c i • α ^ (i : ℕ)) * v := by rw [← hc]
          _ = ∑ i : Fin k, c i • (α ^ (i : ℕ) * v) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Algebra.smul_def, Algebra.smul_def, mul_assoc]
      rw [hstep]
      refine V.sum_mem fun i _ ↦ V.smul_mem (c i) ?_
      rcases mem_scaledSubspace_iff.mp (hw ⟨k - 1 - i.1, by omega⟩) with ⟨vr, hvr, hvrw⟩
      have heq : α ^ (k - 1 - i.1) * (α ^ (i : ℕ) * v) = α ^ (k - 1 - i.1) * vr := by
        rw [← mul_assoc, ← pow_add, show k - 1 - i.1 + i.1 = k - 1 by omega, hvw, hvrw]
      have hvv : α ^ (i : ℕ) * v = vr :=
        mul_left_cancel₀ (pow_ne_zero (k - 1 - i.1) hα0) heq
      rwa [hvv]
    · have hm : j.1 - 1 < k := by omega
      rcases mem_scaledSubspace_iff.mp (hw ⟨j.1 - 1, hm⟩) with ⟨v, hv, hvw⟩
      refine mem_scaledSubspace_iff.mpr ⟨v, hv, ?_⟩
      calc α ^ (j : ℕ) * v = α * (α ^ (j.1 - 1) * v) := by
            rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega)]
        _ = α * w := by rw [hvw]
  have hmul_pow : ∀ m : ℕ, ∀ w ∈ W, α ^ m * w ∈ W := by
    intro m
    induction m with
    | zero => intro w hw; simpa using hw
    | succ m ih =>
      intro w hw
      rw [pow_succ', mul_assoc]
      exact hmulα _ (ih w hw)
  have hmulK : ∀ x ∈ K, ∀ w ∈ W, x * w ∈ W := by
    intro x hx w hw
    have hx' : x ∈ Submodule.span F (Set.range (fun i : Fin k ↦ α ^ (i : ℕ))) := by
      rwa [hspan]
    have hle : Submodule.span F (Set.range (fun i : Fin k ↦ α ^ (i : ℕ))) ≤
        W.comap (LinearMap.mulRight F w) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      exact hmul_pow i.1 w hw
    exact hle hx'
  let WK : Submodule K E :=
    { carrier := W
      add_mem' := W.add_mem
      zero_mem' := W.zero_mem
      smul_mem' := fun c _ hw ↦ hmulK (c : E) c.2 _ hw }
  exact (le_subfieldCore_iff (W := WK)).mpr hWV

/-- For a polynomial spanning family $(1, \alpha, \ldots, \alpha^{k - 1})$ of $K / F$ with
$\alpha \neq 0$, the elementwise inverses $(1, \alpha^{-1}, \ldots, \alpha^{-(k - 1)})$ also
span $K$ over $F$. -/
lemma span_inv_pow_eq_toSubmodule {K : IntermediateField F E} {k : ℕ} {α : E}
    (hαK : α ∈ K) (hα0 : α ≠ 0)
    (hspan : Submodule.span F (Set.range (fun i : Fin k ↦ α ^ (i : ℕ))) = K.toSubmodule) :
    Submodule.span F (Set.range (fun i : Fin k ↦ (α ^ (i : ℕ))⁻¹)) = K.toSubmodule := by
  have hk : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    subst hk0
    have h1 : (1 : E) ∈ Submodule.span F (Set.range (fun i : Fin 0 ↦ α ^ (i : ℕ))) := by
      rw [hspan]; exact K.one_mem
    simp at h1
  have hset : Set.range (fun i : Fin k ↦ (α ^ (i : ℕ))⁻¹) =
      (LinearMap.mulLeft F (α ^ (k - 1))⁻¹) '' Set.range (fun i : Fin k ↦ α ^ (i : ℕ)) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨α ^ (k - 1 - i.1), ⟨⟨k - 1 - i.1, by omega⟩, rfl⟩, ?_⟩
      change (α ^ (k - 1))⁻¹ * α ^ (k - 1 - i.1) = (α ^ (i : ℕ))⁻¹
      have hmul : α ^ (k - 1) = α ^ (i : ℕ) * α ^ (k - 1 - i.1) := by
        rw [← pow_add, show i.1 + (k - 1 - i.1) = k - 1 by omega]
      rw [hmul, mul_inv, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hα0), mul_one]
    · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
      refine ⟨⟨k - 1 - j.1, by omega⟩, ?_⟩
      change (α ^ (k - 1 - j.1))⁻¹ = (α ^ (k - 1))⁻¹ * α ^ (j : ℕ)
      have hmul : α ^ (k - 1) = α ^ (k - 1 - j.1) * α ^ (j : ℕ) := by
        rw [← pow_add, show k - 1 - j.1 + j.1 = k - 1 by omega]
      rw [hmul, mul_inv, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hα0), mul_one]
  rw [hset, ← Submodule.map_span, hspan, ← scaledSubspace_def]
  exact scaledSubspace_toSubmodule_self
    (x := ⟨(α ^ (k - 1))⁻¹, K.inv_mem (K.toSubalgebra.pow_mem hαK _)⟩)
    (fun h ↦ inv_ne_zero (pow_ne_zero _ hα0) (congrArg Subtype.val h))

/-- General reduction-to-core theorem: if $b : \iota \to E$ consists of nonzero elements of $K$
whose inverses $b_i^{-1}$ span $K$ over $F$, then $f_{\mathrm{red}}(V, b) = \mathrm{Core}_K(V)$. -/
theorem reduceSubspace_eq_subfieldCore {K : IntermediateField F E} (V : Submodule F E)
    {b : ι → E} (hb : ∀ i, b i ∈ K ∧ b i ≠ 0)
    (hspan : Submodule.span F (Set.range (fun i ↦ (b i)⁻¹)) = K.toSubmodule) :
    reduceSubspace F V b = subfieldCore K V := by
  refine le_antisymm ?_ (subfieldCore_le_reduceSubspace V hb)
  intro w hw
  rw [mem_reduceSubspace_iff] at hw
  rw [mem_subfieldCore_iff]
  intro c hc0 hcK
  rw [mem_scaledSubspace_iff_inv_mul hc0]
  have hle : Submodule.span F (Set.range (fun i ↦ (b i)⁻¹)) ≤ V.comap (LinearMap.mulRight F w) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact (mem_scaledSubspace_iff_inv_mul (hb i).2).mp (hw i)
  have hc_mem : c⁻¹ ∈ Submodule.span F (Set.range (fun i ↦ (b i)⁻¹)) := by
    rw [hspan]; exact K.inv_mem hcK
  exact hle hc_mem

/-- Puncturing / extension sufficiency: if a family $b : \iota \to E$ of nonzero elements of $K$
contains a sub-family $b \circ f$ whose inverses span $K$ over $F$, then
$f_{\mathrm{red}}(V, b) = \mathrm{Core}_K(V)$. -/
theorem reduceSubspace_eq_subfieldCore_of_comp {K : IntermediateField F E} (V : Submodule F E)
    {b : ι → E} (hb : ∀ i, b i ∈ K ∧ b i ≠ 0) (f : κ → ι)
    (hspan : Submodule.span F (Set.range (fun j ↦ (b (f j))⁻¹)) = K.toSubmodule) :
    reduceSubspace F V b = subfieldCore K V := by
  refine le_antisymm ?_ (subfieldCore_le_reduceSubspace V hb)
  calc reduceSubspace F V b ≤ reduceSubspace F V (b ∘ f) := reduceSubspace_le_comp V b f
    _ = subfieldCore K V := reduceSubspace_eq_subfieldCore V (fun j ↦ hb (f j)) hspan

end ReductionToCore

/-! ### 4. Iterated Grassmann bound and existence of large $K$-linear subspaces -/

section LargeSubfieldLinearSubspace

variable {F V E : Type*} [Field F] [AddCommGroup V] [Module F V] [Field E] [Algebra F E]

/-- Iterated Grassmann dimension bound: the intersection of $h$ subspaces $W_j \le V$ each of
dimension at least $t$ has dimension at least $\dim_F V - h (\dim_F V - t)$. -/
theorem finrank_iInf_ge_sub_mul [FiniteDimensional F V] {h t : ℕ} (W : Fin h → Submodule F V)
    (hW : ∀ j, t ≤ Module.finrank F (W j)) :
    Module.finrank F V - h * (Module.finrank F V - t) ≤ Module.finrank F ↥(⨅ j, W j) := by
  induction h with
  | zero =>
    have htop : (⨅ j : Fin 0, W j) = ⊤ := iInf_of_empty W
    rw [htop, finrank_top]
    simp
  | succ h ih =>
    have hsplit : (⨅ j : Fin (h + 1), W j) = W 0 ⊓ ⨅ j : Fin h, W j.succ := by
      refine le_antisymm
        (le_inf (iInf_le W 0) (le_iInf fun j ↦ iInf_le W j.succ))
        (le_iInf fun j ↦ j.cases inf_le_left fun j' ↦ inf_le_right.trans (iInf_le _ j'))
    rw [hsplit]
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq (W 0) (⨅ j : Fin h, W j.succ)
    have hsup : Module.finrank F ↥(W 0 ⊔ ⨅ j : Fin h, W j.succ) ≤ Module.finrank F V :=
      Submodule.finrank_le _
    have h0 : t ≤ Module.finrank F (W 0) := hW 0
    have hih := ih (fun j ↦ W j.succ) (fun j ↦ hW j.succ)
    have hstep : (h + 1) * (Module.finrank F V - t) =
        h * (Module.finrank F V - t) + (Module.finrank F V - t) := Nat.succ_mul _ _
    omega

/-- Algebraic existence of a large $K$-linear subspace inside a high-dimensional $F$-subspace
$V \le E$: given a polynomial spanning element $\alpha \in K^\times$ for $K / F$ of degree
$k = \dim_F K$ with $\dim_F E = k r$ and $\dim_F E - i \le \dim_F V$, the $K$-core
$W = \mathrm{Core}_K(V)$ satisfies $W \le V$, $r - i \le \dim_K W$, and
$k (r - i) \le \dim_F W$. -/
theorem exists_submodule_K_le_and_finrank_ge_of_pow_span [FiniteDimensional F E]
    (K : IntermediateField F E) {r i : ℕ} {α : E} (hαK : α ∈ K) (hα0 : α ≠ 0)
    (hspan : Submodule.span F
      (Set.range (fun j : Fin (Module.finrank F K) ↦ α ^ (j : ℕ))) = K.toSubmodule)
    (hn : Module.finrank F E = Module.finrank F K * r) {V : Submodule F E}
    (hV : Module.finrank F E - i ≤ Module.finrank F V) :
    ∃ W : Submodule K E, W.restrictScalars F ≤ V ∧
      r - i ≤ Module.finrank K W ∧
      Module.finrank F K * (r - i) ≤ Module.finrank F (W.restrictScalars F) := by
  set k := Module.finrank F K
  have hk_pos : 0 < k := Module.finrank_pos
  have hcore : reduceSubspace F V (fun j : Fin k ↦ α ^ (j : ℕ)) = subfieldCore K V :=
    reduceSubspace_pow_eq_subfieldCore V hαK hα0 hspan
  have hdim_each : ∀ j : Fin k, Module.finrank F E - i ≤
      Module.finrank F (scaledSubspace F (α ^ (j : ℕ)) V) := by
    intro j
    rw [finrank_scaledSubspace (pow_ne_zero j.1 hα0)]
    exact hV
  have hgrass := finrank_iInf_ge_sub_mul (fun j : Fin k ↦ scaledSubspace F (α ^ (j : ℕ)) V)
    hdim_each
  rw [← reduceSubspace_def, hcore] at hgrass
  have hsub_le : Module.finrank F E - (Module.finrank F E - i) ≤ i := by omega
  have hF_dim : k * (r - i) ≤ Module.finrank F (subfieldCore K V) := by
    have hmul_le : k * (Module.finrank F E - (Module.finrank F E - i)) ≤ k * i :=
      Nat.mul_le_mul_left k hsub_le
    have hkr : k * (r - i) = k * r - k * i := Nat.mul_sub_left_distrib k r i
    omega
  refine ⟨subfieldCoreK K V, subfieldCore_le K V, ?_, hF_dim⟩
  have hmul := Module.finrank_mul_finrank F K (subfieldCoreK K V)
  have hW_F : Module.finrank F (subfieldCoreK K V) = Module.finrank F (subfieldCore K V) := rfl
  rw [hW_F] at hmul
  exact (Nat.mul_le_mul_left_iff hk_pos).mp (hmul.symm ▸ hF_dim)

/-- Over a finite field $F$ and a finite extension $E / F$ with intermediate field $K$ of degree
$k = \dim_F K$ and $\dim_F E = k r$, every $F$-subspace $V \le E$ of dimension at least
$\dim_F E - i$ contains a $K$-linear subspace $W \le V$ with $\dim_K W \ge r - i$ and
$\dim_F W \ge k (r - i)$. -/
theorem exists_submodule_K_le_and_finrank_ge [Finite F] [FiniteDimensional F E]
    (K : IntermediateField F E) {r i : ℕ}
    (hn : Module.finrank F E = Module.finrank F K * r) {V : Submodule F E}
    (hV : Module.finrank F E - i ≤ Module.finrank F V) :
    ∃ W : Submodule K E, W.restrictScalars F ≤ V ∧
      r - i ≤ Module.finrank K W ∧
      Module.finrank F K * (r - i) ≤ Module.finrank F (W.restrictScalars F) := by
  obtain ⟨α₀, hα₀⟩ := Field.exists_primitive_element_of_finite_bot (F := F) (E := K)
  have hprim : ∃ α : K, α ≠ 0 ∧ IntermediateField.adjoin F ({α} : Set K) = ⊤ := by
    by_cases h0 : α₀ = 0
    · refine ⟨1, one_ne_zero, ?_⟩
      have htop : (⊥ : IntermediateField F K) = ⊤ := by
        rw [← hα₀, h0]
        exact le_antisymm bot_le (IntermediateField.adjoin_le_iff.mpr (by simp))
      exact le_antisymm le_top (htop.symm.trans_le bot_le)
    · exact ⟨α₀, h0, hα₀⟩
  obtain ⟨α, hα_ne, hα_top⟩ := hprim
  have hint : IsIntegral F α := Algebra.IsIntegral.isIntegral α
  let pb := IntermediateField.adjoin.powerBasis hint
  have hdim_pb : pb.dim = Module.finrank F K := by
    rw [← pb.finrank, hα_top]
    exact LinearEquiv.finrank_eq IntermediateField.topEquiv.toLinearEquiv
  have hspan : Submodule.span F
      (Set.range (fun j : Fin (Module.finrank F K) ↦ (α : E) ^ (j : ℕ))) = K.toSubmodule := by
    refine le_antisymm (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨j, rfl⟩
      exact K.toSubalgebra.pow_mem α.2 j.1
    · intro x hx
      have hx_adjoin : (⟨x, hx⟩ : K) ∈ IntermediateField.adjoin F ({α} : Set K) := by
        rw [hα_top]; trivial
      have hmem :=
        pb.basis.mem_span (⟨⟨x, hx⟩, hx_adjoin⟩ : IntermediateField.adjoin F ({α} : Set K))
      rw [Submodule.mem_span_range_iff_exists_fun] at hmem ⊢
      rcases hmem with ⟨c, hc⟩
      refine ⟨fun j ↦ c (j.cast hdim_pb.symm), ?_⟩
      let valLin : IntermediateField.adjoin F ({α} : Set K) →ₗ[F] E :=
        K.toSubalgebra.val.toLinearMap.comp
          (IntermediateField.adjoin F ({α} : Set K)).toSubalgebra.val.toLinearMap
      have hval : valLin (∑ i, c i • pb.basis i) = x := congrArg valLin hc
      simp only [map_sum, map_smul] at hval
      rw [← hval]
      refine Fintype.sum_equiv (finCongr hdim_pb.symm) _ _ fun j ↦ ?_
      congr 1
      simp [valLin, pb, PowerBasis.basis_eq_pow, IntermediateField.adjoin.powerBasis_gen]
      rfl
  exact exists_submodule_K_le_and_finrank_ge_of_pow_span K α.2
    (fun h ↦ hα_ne (Subtype.ext h)) hspan hn hV

end LargeSubfieldLinearSubspace

end Papers.arxiv_2607_16890
