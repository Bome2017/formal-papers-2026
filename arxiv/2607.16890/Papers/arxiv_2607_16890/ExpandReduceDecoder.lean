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

public import Mathlib.Data.Rat.Floor
public import Papers.arxiv_2607_16890.SubfieldCore
public import Papers.arxiv_2607_16890.FullExpansionProb
public import Papers.arxiv_2607_16890.EvasiveExistence
import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.FieldTheory.Finite.Basic

/-!
# Expand and Reduce Decoding Algorithm and Subfield Grassmannian Extensions

Formalization of the Expand and Reduce (ER) decoding algorithm, pure deletion and pure insertion
recovery, full-$K$ expansion list size, Algorithm 1 iterative reduction, parameter bounds,
end-to-end Case 1 and Case 2 decoding probability bounds, and the subfield Grassmannian and ball
subspace codes from Subsections 3.3–3.4 and Table 1 of Ermes Franch, Chunlei Li, and Angelica
Piccirillo, *"Decoding Desarguesian spread codes beyond half minimum distance"*
(`arXiv:2607.16890v1`).

## Main declarations

* `subfieldSpan_eq_scaledSubspace_of_le`, `expandSubspace_eq_scaledSubspace_of_span_eq`,
  `subfieldCore_sup_scaledSubspace_eq_iff_disjoint`, `subfieldCore_sup_scaledSubspace_eq_iff`,
  `subfieldCore_sup_scaledSubspace_eq_iff_isEvasive`,
  `subfieldCore_sup_scaledSubspace_eq_of_finrank_lt`, `reduceSubspace_sup_scaledSubspace_eq`,
  `reduceSubspace_sup_scaledSubspace_eq_of_isEvasive`,
  `exists_galoisField_2_4_pure_insertion_core_counterexample`: pure deletion and pure insertion
  recovery and the $\mathbb{F}_{16}$ counterexample for the literal pure-insertion criterion.
* `subfieldSpan_sup`, `finrank_subfieldSpan_sup_le`, `natCard_finrank_K_one_le_subfieldSpan`,
  `mul_natCard_finrank_K_one_le_subfieldSpan`: full-$K$ expansion dimension and codeword list size
  bounds.
* `erDecode`, `erCeilDiv`, `erMaxExp`, `erIterStep`, `erIter`, `maxInterferenceDim`,
  `erDecode_eq_scaledSubspace`, `erDecode_eq_scaledSubspace_of_isEvasive`,
  `erDecode_eq_bot_of_strict`, `finrank_expandSubspace_inf_lt_of_mul_maxInterferenceDim_lt`,
  `mul_add_le_iff_le_div`, `mul_lt_of_le_erMaxExp`, `le_erCeilDiv_sub_one_of_mul_lt_and_le_mul`,
  `mul_le_mul_of_er_bounds`, `mul_lt_mul_of_er_bounds_strict`, `er_eq11_counterexample`,
  `er_table1_counterexample`: the ER decoder, Algorithm 1 iteration, parameter inequalities, and
  explicit errata witnesses.
* `prob_erExpansion_and_decode_case1`, `prob_erDecode_eq_scaledSubspace_case1`,
  `prob_erDecode_eq_scaledSubspace_case1_of_mul_lt`, `prob_expandSubspace_strict_case2`,
  `prob_erDecode_eq_bot_case2`: end-to-end Case 1 and Case 2 probabilistic analyses.
* `subfieldGrassmannian`, `subfieldGrassmannian_one_eq_desarguesianSpread`,
  `isConstantDimCode_subfieldGrassmannian`, `isMinDistCode_subfieldGrassmannian`,
  `ncard_subfieldGrassmannian`, `ncard_subfieldGrassmannian_eq_prod`,
  `ncard_subfieldGrassmannian_le_half`, `subfieldBall`, `isMinDistCode_subfieldBall`,
  `subfieldGrassmannian_max_card_counterexample`: subfield Grassmannian and ball subspace codes.

## Source correspondence

* `Decoding.tex`:
  * Pure deletion and pure insertion recovery (lines 289–290):
    `expandSubspace_eq_scaledSubspace_of_span_eq`, `subfieldCore_sup_scaledSubspace_eq_iff`,
    `reduceSubspace_sup_scaledSubspace_eq`,
    `exists_galoisField_2_4_pure_insertion_core_counterexample`.
  * Full-$K$ expansion list size (lines 305–309): `finrank_subfieldSpan_sup_le`,
    `natCard_finrank_K_one_le_subfieldSpan`, `mul_natCard_finrank_K_one_le_subfieldSpan`.
  * ER decoder, Equations (3)–(11), and Algorithm 1 (lines 294–298, 316–430):
    `erDecode`, `erMaxExp`, `erIterStep`, `erIter`, `maxInterferenceDim`,
    `erDecode_eq_scaledSubspace`, `erDecode_eq_bot_of_strict`, `mul_add_le_iff_le_div`,
    `mul_lt_of_le_erMaxExp`, `le_erCeilDiv_sub_one_of_mul_lt_and_le_mul`,
    `mul_le_mul_of_er_bounds`, `er_eq11_counterexample`.
  * Figure 1 overview and Case 1 / Case 2 success and failure probabilities (lines 433–553):
    `prob_erExpansion_and_decode_case1`, `prob_erDecode_eq_scaledSubspace_case1`,
    `prob_expandSubspace_strict_case2`, `prob_erDecode_eq_bot_case2`.
  * Subsection 3.4 (lines 566–583): `subfieldGrassmannian`, `subfieldBall`,
    `isConstantDimCode_subfieldGrassmannian`, `isMinDistCode_subfieldGrassmannian`,
    `ncard_subfieldGrassmannian`, `ncard_subfieldGrassmannian_eq_prod`,
    `isMinDistCode_subfieldBall`, `subfieldGrassmannian_max_card_counterexample`.
  * Table 1 ER row (line 755): `er_table1_counterexample`.

## Formalization Notes

* `Decoding.tex:289` asserts that pure insertion decoding of $a K \oplus B$ recovers $a K$
  whenever $B$ contains no nonzero $K$-subspace. The exact condition is that
  $\pi_a(B) \le E / a K$ contains no nonzero $K$-subspace
  (`subfieldCore_sup_scaledSubspace_eq_iff`). Over
  $\mathbb{F}_2 \subset \mathbb{F}_4 \subset \mathbb{F}_{16}$, there is a $2$-dimensional $B$
  disjoint from $\mathbb{F}_4$ with $\mathrm{Core}_{\mathbb{F}_4}(B) = \{0\}$ yet
  $\mathrm{Core}_{\mathbb{F}_4}(\mathbb{F}_4 \oplus B) = \mathbb{F}_{16} \neq \mathbb{F}_4$
  (`exists_galoisField_2_4_pure_insertion_core_counterexample`).
* `Decoding.tex:388` (Equation (11)) states $t < (k - d)(\lfloor (n - r) / k \rfloor - 1)$ as a
  consequence of Equations (4) and (7). The true consequence is $k t \le (k - d)(n - r + 1 - k)$
  (`mul_le_mul_of_er_bounds`), whereas Equation (11) fails at $(4, 2, 8, 1, 2, 1)$
  (`er_eq11_counterexample`).
* `Decoding.tex:755` (Table 1, ER row) prints $t < (k - d)(\lfloor (n - k) / k \rfloor - 1)$,
  which disagrees with Equation (11), fails at $(4, 2, 8, 1, 2, 1)$, and admits
  $(3, 6, 18, 0, 1, 11)$ violating Equation (6) (`er_table1_counterexample`).
* `Decoding.tex:571-574` states that $\mathrm{Gr}_K(i, E)$ achieves maximal cardinality at
  $i \in \{\lfloor n / 2 \rfloor, \lceil n / 2 \rceil\}$ and writes $\binom{n}{i}_{q^k}$. The true
  cardinality is $\binom{r}{i}_{q^k}$ ($r = \dim_K E = n / k$), maximized at
  $i \in \{\lfloor r / 2 \rfloor, \lceil r / 2 \rceil\}$
  (`ncard_subfieldGrassmannian`, `ncard_subfieldGrassmannian_le_half`,
  `subfieldGrassmannian_max_card_counterexample`).
-/

public section

namespace Papers.arxiv_2607_16890

open SubspaceCode

/-! ### 1. Pure deletion and pure insertion recovery -/

section PureDeletionAndInsertion

variable {F E ι : Type*} [Field F] [Field E] [Algebra F E]

/-- Any nonzero $F$-subspace $U \le a K$ has $K$-span equal to $a K$. -/
theorem subfieldSpan_eq_scaledSubspace_of_le {K : IntermediateField F E} {a : E}
    {U : Submodule F E} (hU : U ≤ scaledSubspace F a K.toSubmodule) (hU0 : U ≠ ⊥) :
    (subfieldSpan K U).restrictScalars F = scaledSubspace F a K.toSubmodule := by
  have hle : subfieldSpan K U ≤ Submodule.span K ({a} : Set E) :=
    subfieldSpan_le_iff.mpr (by rwa [← scaledSubspace_toSubmodule_eq_span])
  obtain ⟨u, huU, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU0
  rcases mem_scaledSubspace_iff.mp (hU huU) with ⟨c, hcK, rfl⟩
  have hc0 : c ≠ 0 := fun h ↦ hu0 (by simp [h])
  have ha_mem : a ∈ subfieldSpan K U := by
    have hsmul := (subfieldSpan K U).smul_mem (⟨c⁻¹, K.inv_mem hcK⟩ : K) (le_subfieldSpan K U huU)
    have heq : (⟨c⁻¹, K.inv_mem hcK⟩ : K) • (a * c) = a := by
      change c⁻¹ * (a * c) = a; rw [mul_left_comm, inv_mul_cancel₀ hc0, mul_one]
    rwa [heq] at hsmul
  have hge : Submodule.span K ({a} : Set E) ≤ subfieldSpan K U :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ha_mem)
  rw [le_antisymm hle hge, ← scaledSubspace_toSubmodule_eq_span]

/-- Pure deletion recovery: expanding any nonzero $U \le a K$ by a family spanning $K$ over $F$
recovers the codeword $a K$. -/
theorem expandSubspace_eq_scaledSubspace_of_span_eq {K : IntermediateField F E} {a : E}
    {U : Submodule F E} (hU : U ≤ scaledSubspace F a K.toSubmodule) (hU0 : U ≠ ⊥)
    {b : ι → E} (hb : Submodule.span F (Set.range b) = K.toSubmodule) :
    expandSubspace F U b = scaledSubspace F a K.toSubmodule := by
  rw [expandSubspace_eq_subfieldSpan U hb, subfieldSpan_eq_scaledSubspace_of_le hU hU0]

/-- Disjoint-codeword characterization of $\mathrm{Core}_K(a K \sqcup B) = a K$ for $a \neq 0$:
no other codeword $x K$ ($x \neq 0$, $a K \cap x K = \{0\}$) is contained in $a K \sqcup B$. -/
theorem subfieldCore_sup_scaledSubspace_eq_iff_disjoint {K : IntermediateField F E} {a : E}
    (ha : a ≠ 0) (B : Submodule F E) :
    subfieldCore K (scaledSubspace F a K.toSubmodule ⊔ B) = scaledSubspace F a K.toSubmodule ↔
      ∀ x : E, x ≠ 0 →
        Disjoint (scaledSubspace F a K.toSubmodule) (scaledSubspace F x K.toSubmodule) →
        ¬ (scaledSubspace F x K.toSubmodule ≤ scaledSubspace F a K.toSubmodule ⊔ B) := by
  have haK_le : scaledSubspace F a K.toSubmodule ≤
      subfieldCore K (scaledSubspace F a K.toSubmodule ⊔ B) := by
    rw [scaledSubspace_toSubmodule_eq_span K a, le_subfieldCore_iff,
      ← scaledSubspace_toSubmodule_eq_span]; exact le_sup_left
  constructor
  · intro hcore x hx0 hdisj hxle
    have hxcore : scaledSubspace F x K.toSubmodule ≤ scaledSubspace F a K.toSubmodule := by
      rw [← hcore, scaledSubspace_toSubmodule_eq_span K x, le_subfieldCore_iff,
        ← scaledSubspace_toSubmodule_eq_span]; exact hxle
    have hxmem := self_mem_scaledSubspace_toSubmodule K x
    exact hx0 (Submodule.disjoint_def.mp hdisj x (hxcore hxmem) hxmem)
  · intro hno; refine le_antisymm ?_ haK_le; intro x hx; by_contra hxa
    have hx0 : x ≠ 0 := fun h0 ↦ hxa (h0 ▸ Submodule.zero_mem _)
    have hdisj := (scaledSubspace_toSubmodule_eq_or_disjoint (K := K) ha hx0).resolve_left fun h ↦
      hxa (h ▸ self_mem_scaledSubspace_toSubmodule K x)
    apply hno x hx0 hdisj
    have hspan_le : Submodule.span K ({x} : Set E) ≤
        subfieldCoreK K (scaledSubspace F a K.toSubmodule ⊔ B) :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (mem_subfieldCoreK_iff.mpr hx))
    have hle_core : scaledSubspace F x K.toSubmodule ≤
        subfieldCore K (scaledSubspace F a K.toSubmodule ⊔ B) := by
      rw [scaledSubspace_toSubmodule_eq_span K x, ← restrictScalars_subfieldCoreK]
      exact fun v hv ↦ hspan_le hv
    exact hle_core.trans (subfieldCore_le K _)

/-- Quotient characterization of $\mathrm{Core}_K(a K \sqcup B) = a K$ for $a \neq 0$: the
quotient image $\pi_a(B) \le E / a K$ contains no nonzero $K$-subspace. -/
theorem subfieldCore_sup_scaledSubspace_eq_iff {K : IntermediateField F E} {a : E} (ha : a ≠ 0)
    (B : Submodule F E) :
    subfieldCore K (scaledSubspace F a K.toSubmodule ⊔ B) = scaledSubspace F a K.toSubmodule ↔
      ∀ W : Submodule K (E ⧸ Submodule.span K ({a} : Set E)),
        (W.restrictScalars F).map (quotientModSpanEquiv K a).toLinearMap ≤
          B.map (quotientMap K a) → W = ⊥ := by
  have hmap_sup : (scaledSubspace F a K.toSubmodule ⊔ B).map (quotientMap K a) =
      B.map (quotientMap K a) := by
    have h0 : (scaledSubspace F a K.toSubmodule).map (quotientMap K a) = ⊥ :=
      (Submodule.eq_bot_iff _).mpr <| by
        rintro _ ⟨x, hx, rfl⟩; exact LinearMap.mem_ker.mp (by rw [ker_quotientMap]; exact hx)
    rw [Submodule.map_sup, h0, bot_sup_eq]
  have hle_iff : ∀ S : Submodule F E,
      S ≤ scaledSubspace F a K.toSubmodule ⊔ B ↔
        S.map (quotientMap K a) ≤ B.map (quotientMap K a) := fun S ↦ by
    refine ⟨fun h ↦ hmap_sup ▸ Submodule.map_mono h, fun h s hs ↦ ?_⟩
    rcases h ⟨s, hs, rfl⟩ with ⟨b, hbB, hbq⟩
    simpa [sub_add_cancel] using Submodule.add_mem_sup (quotientMap_eq_iff_sub_mem.mp hbq) hbB
  rw [subfieldCore_sup_scaledSubspace_eq_iff_disjoint ha B]; constructor
  · intro hno W hWle; by_contra hW0
    obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW0
    let L : Submodule K (E ⧸ Submodule.span K ({a} : Set E)) := Submodule.span K ({w} : Set _)
    have hL_mem : (L.restrictScalars F).map (quotientModSpanEquiv K a).toLinearMap ∈
        quotientDesarguesianSpread K a :=
      mem_quotientDesarguesianSpread_iff_exists_finrank_eq_one.mpr
        ⟨L, finrank_span_singleton hw0, rfl⟩
    rcases (mem_quotientDesarguesianSpread_iff_disjoint ha).mp hL_mem with ⟨x, hx0, hdisj, hxW⟩
    have hLleW : L.restrictScalars F ≤ W.restrictScalars F :=
      fun v hv ↦ Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hwW) hv
    exact hno x hx0 hdisj.symm ((hle_iff _).mpr (hxW ▸ (Submodule.map_mono hLleW).trans hWle))
  · intro hW x hx0 hdisj hxle
    have hne := (disjoint_scaledSubspace_toSubmodule_iff hx0 ha).mp hdisj.symm
    have hmem : (scaledSubspace F x K.toSubmodule).map (quotientMap K a) ∈
        quotientDesarguesianSpread K a :=
      mem_quotientDesarguesianSpread_iff.mpr ⟨x, hx0, hne, rfl⟩
    rcases mem_quotientDesarguesianSpread_iff_exists_finrank_eq_one.mp hmem with ⟨L, hL1, hLeq⟩
    have hLbot : L = ⊥ := hW L (hLeq ▸ (hle_iff _).mp hxle)
    rw [hLbot, finrank_bot] at hL1; omega

/-- Evasiveness characterization of $\mathrm{Core}_K(a K \sqcup B) = a K$ for $a \neq 0$:
equivalently, $\pi_a(B)$ is $(\pi_a(\boldsymbol{\mathcal{D}}), k - 1)$-evasive. -/
theorem subfieldCore_sup_scaledSubspace_eq_iff_isEvasive [FiniteDimensional F E]
    {K : IntermediateField F E} {a : E} (ha : a ≠ 0) (B : Submodule F E) :
    subfieldCore K (scaledSubspace F a K.toSubmodule ⊔ B) = scaledSubspace F a K.toSubmodule ↔
      IsEvasive (quotientDesarguesianSpread K a) (Module.finrank F K - 1)
        (B.map (quotientMap K a)) := by
  have : FiniteDimensional F K := Submodule.finiteDimensional_of_le (le_top : K.toSubmodule ≤ ⊤)
  have hkpos : 0 < Module.finrank F K := Module.finrank_pos
  have hspread := isPartialSpread_quotientDesarguesianSpread (K := K) ha
  rw [subfieldCore_sup_scaledSubspace_eq_iff ha B, isEvasive_iff]; constructor
  · intro hno S hS
    have hdimS : Module.finrank F S = Module.finrank F K := hspread.1 S hS
    have hle : Module.finrank F ↥(B.map (quotientMap K a) ⊓ S) ≤ Module.finrank F K :=
      hdimS ▸ Submodule.finrank_mono inf_le_right
    have hne : Module.finrank F ↥(B.map (quotientMap K a) ⊓ S) ≠ Module.finrank F K := by
      intro heq
      have hSle : S ≤ B.map (quotientMap K a) :=
        inf_eq_right.mp (Submodule.eq_of_le_of_finrank_eq inf_le_right (heq.trans hdimS.symm))
      rcases mem_quotientDesarguesianSpread_iff_exists_finrank_eq_one.mp hS with ⟨L, hL1, rfl⟩
      rw [hno L hSle, finrank_bot] at hL1; omega
    omega
  · intro hev W hWle; by_contra hW0
    obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW0
    let L : Submodule K (E ⧸ Submodule.span K ({a} : Set E)) := Submodule.span K ({w} : Set _)
    let S := (L.restrictScalars F).map (quotientModSpanEquiv K a).toLinearMap
    have hS : S ∈ quotientDesarguesianSpread K a :=
      mem_quotientDesarguesianSpread_iff_exists_finrank_eq_one.mpr
        ⟨L, finrank_span_singleton hw0, rfl⟩
    have hLle : L.restrictScalars F ≤ W.restrictScalars F :=
      fun v hv ↦ Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hwW) hv
    have hbound := hev S hS
    rw [inf_eq_right.mpr ((Submodule.map_mono hLle).trans hWle), hspread.1 S hS] at hbound; omega

/-- Any insertion subspace $B$ of $F$-dimension strictly less than $\dim_F K$ automatically
satisfies $\mathrm{Core}_K(a K \sqcup B) = a K$ for every $a \neq 0$. -/
theorem subfieldCore_sup_scaledSubspace_eq_of_finrank_lt [FiniteDimensional F E]
    {K : IntermediateField F E} {a : E} (ha : a ≠ 0) {B : Submodule F E}
    (hB : Module.finrank F B < Module.finrank F K) :
    subfieldCore K (scaledSubspace F a K.toSubmodule ⊔ B) = scaledSubspace F a K.toSubmodule := by
  rw [subfieldCore_sup_scaledSubspace_eq_iff_isEvasive ha B, isEvasive_iff]
  intro S _
  have h1 := Submodule.finrank_mono (inf_le_left (a := B.map (quotientMap K a)) (b := S))
  have h2 := Submodule.finrank_map_le (quotientMap K a) B
  omega

/-- Pure insertion recovery: reducing $a K \sqcup B$ along a family $b$ of nonzero elements of $K$
whose inverses span $K$ over $F$ recovers $a K$ whenever $\mathrm{Core}_K(a K \sqcup B) = a K$. -/
theorem reduceSubspace_sup_scaledSubspace_eq {K : IntermediateField F E} {a : E}
    {B : Submodule F E}
    (hcore : subfieldCore K (scaledSubspace F a K.toSubmodule ⊔ B) =
      scaledSubspace F a K.toSubmodule)
    {b : ι → E} (hb : ∀ i, b i ∈ K ∧ b i ≠ 0)
    (hspan : Submodule.span F (Set.range (fun i ↦ (b i)⁻¹)) = K.toSubmodule) :
    reduceSubspace F (scaledSubspace F a K.toSubmodule ⊔ B) b =
      scaledSubspace F a K.toSubmodule := by
  rw [reduceSubspace_eq_subfieldCore _ hb hspan, hcore]

/-- Pure insertion recovery under $(\pi_a(\boldsymbol{\mathcal{D}}), k - 1)$-evasiveness of the
quotient image $\pi_a(B)$. -/
theorem reduceSubspace_sup_scaledSubspace_eq_of_isEvasive [FiniteDimensional F E]
    {K : IntermediateField F E} {a : E} (ha : a ≠ 0) {B : Submodule F E}
    (hev : IsEvasive (quotientDesarguesianSpread K a) (Module.finrank F K - 1)
      (B.map (quotientMap K a)))
    {b : ι → E} (hb : ∀ i, b i ∈ K ∧ b i ≠ 0)
    (hspan : Submodule.span F (Set.range (fun i ↦ (b i)⁻¹)) = K.toSubmodule) :
    reduceSubspace F (scaledSubspace F a K.toSubmodule ⊔ B) b =
      scaledSubspace F a K.toSubmodule :=
  reduceSubspace_sup_scaledSubspace_eq
    ((subfieldCore_sup_scaledSubspace_eq_iff_isEvasive ha B).mpr hev) hb hspan

/-- Counterexample in $\mathbb{F}_2 \subset \mathbb{F}_4 \subset \mathbb{F}_{16}$ showing that
$\mathrm{Core}_K(B) = \{0\}$ and $K \cap B = \{0\}$ do not guarantee
$\mathrm{Core}_K(K \sqcup B) = K$: there exists a $2$-dimensional subspace $B \le \mathbb{F}_{16}$
disjoint from $K \cong \mathbb{F}_4$ with $\mathrm{Core}_K(B) = \{0\}$, yet
$\mathrm{Core}_K(K \sqcup B) = \mathbb{F}_{16} \neq K$ and every valid reduction fails. -/
theorem exists_galoisField_2_4_pure_insertion_core_counterexample :
    ∃ (K : IntermediateField (ZMod 2) (GaloisField 2 4))
      (B : Submodule (ZMod 2) (GaloisField 2 4)),
      Module.finrank (ZMod 2) K = 2 ∧
      Module.finrank (ZMod 2) B = 2 ∧
      Disjoint K.toSubmodule B ∧
      subfieldCore K B = ⊥ ∧
      subfieldCore K (K.toSubmodule ⊔ B) = ⊤ ∧
      subfieldCore K (K.toSubmodule ⊔ B) ≠ K.toSubmodule ∧
      ∀ (n : ℕ) (b : Fin n → GaloisField 2 4),
        (∀ i, b i ∈ K ∧ b i ≠ 0) →
        Submodule.span (ZMod 2) (Set.range (fun i ↦ (b i)⁻¹)) = K.toSubmodule →
        reduceSubspace (ZMod 2) (K.toSubmodule ⊔ B) b ≠ K.toSubmodule := by
  have hfin2 : Module.finrank (ZMod 2) (GaloisField 2 2) = 2 := GaloisField.finrank 2 (by decide)
  have hfin4 : Module.finrank (ZMod 2) (GaloisField 2 4) = 4 := GaloisField.finrank 2 (by decide)
  obtain ⟨f⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := ZMod 2) (K := GaloisField 2 2)
    (L := GaloisField 2 4) (by rw [hfin2, hfin4]; exact ⟨2, rfl⟩)
  let K : IntermediateField (ZMod 2) (GaloisField 2 4) := f.fieldRange
  have hK : Module.finrank (ZMod 2) K = 2 :=
    f.equivFieldRange.symm.toLinearEquiv.finrank_eq.trans hfin2
  have hKto : Module.finrank (ZMod 2) K.toSubmodule = 2 := hK
  obtain ⟨ω, hωK, hωF⟩ :
      ∃ ω : GaloisField 2 4, ω ∈ K ∧ ω ∉ Set.range (algebraMap (ZMod 2) _) := by
    by_contra h; push Not at h
    have hle : K.toSubmodule ≤ Submodule.span (ZMod 2) ({(1 : GaloisField 2 4)} : Set _) := by
      intro x hx; rcases h x hx with ⟨c, rfl⟩
      exact Submodule.mem_span_singleton.mpr ⟨c, by simp [Algebra.smul_def]⟩
    have hdim := Submodule.finrank_mono hle
    rw [hKto, finrank_span_singleton (one_ne_zero : (1 : GaloisField 2 4) ≠ 0)] at hdim; omega
  obtain ⟨β, hβK⟩ : ∃ β : GaloisField 2 4, β ∉ K := by
    by_contra h; push Not at h
    have htop : K.toSubmodule = ⊤ := eq_top_iff.mpr fun x _ ↦ h x
    have hdim := congrArg (fun M : Submodule (ZMod 2) _ ↦ Module.finrank (ZMod 2) M) htop
    rw [hKto, finrank_top, hfin4] at hdim; omega
  let B : Submodule (ZMod 2) (GaloisField 2 4) := Submodule.span (ZMod 2) {β, ω * β + 1}
  have hlin : ∀ c₁ c₂ : ZMod 2, c₁ • β + c₂ • (ω * β + 1) ∈ K → c₁ = 0 ∧ c₂ = 0 := by
    intro c₁ c₂ hmem
    have hrew : c₁ • β + c₂ • (ω * β + 1) =
        (algebraMap (ZMod 2) (GaloisField 2 4) c₁ +
          algebraMap (ZMod 2) (GaloisField 2 4) c₂ * ω) * β +
        algebraMap (ZMod 2) (GaloisField 2 4) c₂ := by simp only [Algebra.smul_def]; ring
    rw [hrew] at hmem
    have hmulK := K.sub_mem hmem (K.algebraMap_mem c₂)
    simp only [add_sub_cancel_right] at hmulK
    have hcoeff0 : algebraMap (ZMod 2) (GaloisField 2 4) c₁ +
        algebraMap (ZMod 2) (GaloisField 2 4) c₂ * ω = 0 := by
      by_contra hne
      have hcoeffK := K.add_mem (K.algebraMap_mem c₁) (K.mul_mem (K.algebraMap_mem c₂) hωK)
      have hβ := K.mul_mem (K.inv_mem hcoeffK) hmulK
      rw [inv_mul_cancel_left₀ hne] at hβ; exact hβK hβ
    have hc₂ : c₂ = 0 := by
      by_contra hc₂0
      have hc₂map : algebraMap (ZMod 2) (GaloisField 2 4) c₂ ≠ 0 := (map_ne_zero _).mpr hc₂0
      refine hωF ⟨-c₁ * c₂⁻¹, ?_⟩
      rw [map_mul, map_neg, map_inv₀]
      have h1 := eq_neg_of_add_eq_zero_right hcoeff0
      calc -(algebraMap (ZMod 2) (GaloisField 2 4) c₁) *
              (algebraMap (ZMod 2) (GaloisField 2 4) c₂)⁻¹
          = (algebraMap (ZMod 2) (GaloisField 2 4) c₂ * ω) *
              (algebraMap (ZMod 2) (GaloisField 2 4) c₂)⁻¹ := by rw [← h1]
        _ = ω := by rw [mul_comm, inv_mul_cancel_left₀ hc₂map]
    rw [hc₂, map_zero, zero_mul, add_zero] at hcoeff0
    exact ⟨(map_eq_zero _).mp hcoeff0, hc₂⟩
  have hdisj : Disjoint K.toSubmodule B := Submodule.disjoint_def.mpr fun x hxK hxB ↦ by
    rcases Submodule.mem_span_pair.mp hxB with ⟨c₁, c₂, rfl⟩
    rcases hlin c₁ c₂ hxK with ⟨rfl, rfl⟩; simp
  have hLI : LinearIndependent (ZMod 2) ![β, ω * β + 1] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have h0 : c 0 • β + c 1 • (ω * β + 1) ∈ K := by
      have : c 0 • β + c 1 • (ω * β + 1) = 0 := by simpa [Fin.sum_univ_two] using hc
      rw [this]; exact K.zero_mem
    rcases hlin (c 0) (c 1) h0 with ⟨h0', h1'⟩
    intro i; fin_cases i <;> assumption
  have hBdim : Module.finrank (ZMod 2) B = 2 := by
    have hrg : Set.range ![β, ω * β + 1] = {β, ω * β + 1} := by
      ext y
      simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.exists_fin_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      tauto
    rw [show B = Submodule.span (ZMod 2) (Set.range ![β, ω * β + 1]) by rw [hrg],
      finrank_span_eq_card hLI, Fintype.card_fin]
  have hcoreB : subfieldCore K B = ⊥ := by
    by_contra hne
    have hKpos : 0 < Module.finrank K (subfieldCoreK K B) :=
      Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr fun h0 ↦ hne (by
        rw [← restrictScalars_subfieldCoreK, h0, Submodule.restrictScalars_bot]))
    have hdim_mul := Module.finrank_mul_finrank (ZMod 2) K (subfieldCoreK K B)
    have hdim_le : Module.finrank (ZMod 2) (subfieldCore K B) ≤ 2 :=
      (Submodule.finrank_mono (subfieldCore_le K B)).trans_eq hBdim
    have hdim_eq : Module.finrank (ZMod 2) (subfieldCore K B) = 2 := by
      rw [← restrictScalars_subfieldCoreK] at hdim_le ⊢
      have h2 : Module.finrank (ZMod 2) (subfieldCoreK K B) =
          2 * Module.finrank K (subfieldCoreK K B) := by rw [← hdim_mul, hK]
      have h3 : Module.finrank (ZMod 2) (subfieldCoreK K B) ≤ 2 := hdim_le
      change Module.finrank (ZMod 2) (subfieldCoreK K B) = 2
      nlinarith
    have hBeq : subfieldCore K B = B :=
      Submodule.eq_of_le_of_finrank_eq (subfieldCore_le K B) (hdim_eq.trans hBdim.symm)
    have hωβB : ω * β ∈ B := hBeq ▸ mul_mem_subfieldCore hωK (hBeq.symm ▸ Submodule.subset_span
      (by simp))
    have h1B : (1 : GaloisField 2 4) ∈ B := by
      simpa using B.sub_mem (Submodule.subset_span (by simp : ω * β + 1 ∈ _)) hωβB
    exact one_ne_zero (Submodule.disjoint_def.mp hdisj 1 K.one_mem h1B)
  have hsup_top : K.toSubmodule ⊔ B = ⊤ := Submodule.eq_top_of_finrank_eq <| by
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq K.toSubmodule B
    rw [disjoint_iff.mp hdisj, finrank_bot, add_zero, hKto, hBdim] at hgrass; omega
  have hcore_top : subfieldCore K (K.toSubmodule ⊔ B) = ⊤ := by
    rw [hsup_top]; exact eq_top_iff.mpr
      ((le_subfieldCore_iff (W := (⊤ : Submodule K (GaloisField 2 4)))).mpr le_rfl)
  have htop_ne : (⊤ : Submodule (ZMod 2) (GaloisField 2 4)) ≠ K.toSubmodule := fun h ↦ by
    have hdim := congrArg (fun M : Submodule (ZMod 2) _ ↦ Module.finrank (ZMod 2) M) h
    rw [finrank_top, hfin4, hKto] at hdim; omega
  refine ⟨K, B, hK, hBdim, hdisj, hcoreB, hcore_top, hcore_top ▸ htop_ne,
    fun _ b hb hspan ↦ ?_⟩
  rw [reduceSubspace_eq_subfieldCore _ hb hspan, hcore_top]; exact htop_ne

end PureDeletionAndInsertion

/-! ### 2. Full-$K$ expansion dimension and codeword list size -/

section FullExpansionListSize

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- The $K$-span distributes over the join of $F$-subspaces. -/
lemma subfieldSpan_sup (K : IntermediateField F E) (U B : Submodule F E) :
    subfieldSpan K (U ⊔ B) = subfieldSpan K U ⊔ subfieldSpan K B := by
  refine le_antisymm (subfieldSpan_le_iff.mpr (sup_le
    ((le_subfieldSpan K U).trans fun _ hx ↦ Submodule.mem_sup_left hx)
    ((le_subfieldSpan K B).trans fun _ hx ↦ Submodule.mem_sup_right hx)))
    (sup_le (subfieldSpan_le_iff.mpr (le_sup_left.trans (le_subfieldSpan K _)))
      (subfieldSpan_le_iff.mpr (le_sup_right.trans (le_subfieldSpan K _))))

/-- If $U \le a K$ and $B \le E$ is finite-dimensional over $F$, then the $K$-span of $U \sqcup B$
has $K$-dimension at most $\dim_F B + 1$. -/
theorem finrank_subfieldSpan_sup_le [FiniteDimensional F E] {K : IntermediateField F E} {a : E}
    {U B : Submodule F E} (hU : U ≤ scaledSubspace F a K.toSubmodule) :
    Module.finrank K (subfieldSpan K (U ⊔ B)) ≤ Module.finrank F B + 1 := by
  rw [subfieldSpan_sup]
  have hUdim : Module.finrank K (subfieldSpan K U) ≤ 1 := by
    have hle : subfieldSpan K U ≤ Submodule.span K ({a} : Set E) :=
      subfieldSpan_le_iff.mpr (by rwa [← scaledSubspace_toSubmodule_eq_span])
    have h1 : Module.finrank K (Submodule.span K ({a} : Set E)) ≤ 1 := by
      by_cases ha0 : a = 0
      · rw [ha0, Submodule.span_zero_singleton, finrank_bot]; exact Nat.zero_le 1
      · rw [finrank_span_singleton ha0]
    exact (Submodule.finrank_mono hle).trans h1
  have hBdim : Module.finrank K (subfieldSpan K B) ≤ Module.finrank F B := by
    classical
    let v := Module.finBasis F B
    let s : Finset E := Finset.univ.image fun i ↦ (v i : E)
    have hle : subfieldSpan K B ≤ Submodule.span K (s : Set E) := by
      refine subfieldSpan_le_iff.mpr fun b hb ↦ ?_
      have hbeq : b = ∑ i, (algebraMap F K (v.repr ⟨b, hb⟩ i)) • (v i : E) := by
        have hval := congrArg Subtype.val (v.sum_repr ⟨b, hb⟩)
        rw [Submodule.coe_sum] at hval
        simpa [Algebra.smul_def] using hval.symm
      rw [Submodule.restrictScalars_mem, hbeq]
      refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    calc Module.finrank K (subfieldSpan K B)
        ≤ Module.finrank K (Submodule.span K (s : Set E)) := Submodule.finrank_mono hle
      _ ≤ s.card := by simpa using finrank_span_le_card (R := K) (s : Set E)
      _ ≤ Fintype.card (Fin (Module.finrank F B)) := Finset.card_image_le
      _ = Module.finrank F B := Fintype.card_fin _
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq (subfieldSpan K U) (subfieldSpan K B)
  omega

/-- Number of $1$-dimensional $K$-subspaces contained in $\mathrm{span}_K(U \sqcup B)$ is at most
$\sum_{j=0}^{t} q^{k j}$ when $U \le a K$ and $\dim_F B = t$. -/
theorem natCard_finrank_K_one_le_subfieldSpan [Finite F] [FiniteDimensional F E]
    {K : IntermediateField F E} {a : E} {U B : Submodule F E} {t : ℕ}
    (hU : U ≤ scaledSubspace F a K.toSubmodule) (hB : Module.finrank F B = t) :
    Nat.card {W : Submodule K E // Module.finrank K W = 1 ∧ W ≤ subfieldSpan K (U ⊔ B)} ≤
      ∑ j ∈ Finset.range (t + 1), Nat.card F ^ (Module.finrank F K * j) := by
  have : FiniteDimensional F K := Submodule.finiteDimensional_of_le (le_top : K.toSubmodule ≤ ⊤)
  have : Finite K := Module.finite_of_finite F
  have hcardK : Nat.card K = Nat.card F ^ Module.finrank F K := by
    cases nonempty_fintype F; cases nonempty_fintype K
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Module.card_eq_pow_finrank (K := F) (V := K)]
  have heq :
      Nat.card {W : Submodule K E // Module.finrank K W = 1 ∧ W ≤ subfieldSpan K (U ⊔ B)} =
      Nat.card {W : Submodule K E // W ≤ subfieldSpan K (U ⊔ B) ∧ Module.finrank K W = 1} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ and_comm)
  rw [heq, Submodule.natCard_le_and_finrank_eq, qBinom_one_right, hcardK]
  have hdim : Module.finrank K (subfieldSpan K (U ⊔ B)) ≤ t + 1 :=
    hB ▸ finrank_subfieldSpan_sup_le hU
  calc ∑ j ∈ Finset.range (Module.finrank K (subfieldSpan K (U ⊔ B))),
          (Nat.card F ^ Module.finrank F K) ^ j
      ≤ ∑ j ∈ Finset.range (t + 1), (Nat.card F ^ Module.finrank F K) ^ j :=
        Finset.sum_le_sum_of_subset (Finset.range_mono hdim)
    _ = ∑ j ∈ Finset.range (t + 1), Nat.card F ^ (Module.finrank F K * j) :=
        Finset.sum_congr rfl fun j _ ↦ (pow_mul _ _ _).symm

/-- Cleared-denominator form of the full-$K$ expansion list size bound:
$(q^k - 1) \cdot |\{W \le \mathrm{span}_K(U \sqcup B) : \dim_K W = 1\}| \le q^{k(t+1)} - 1$. -/
theorem mul_natCard_finrank_K_one_le_subfieldSpan [Finite F] [FiniteDimensional F E]
    {K : IntermediateField F E} {a : E} {U B : Submodule F E} {t : ℕ}
    (hU : U ≤ scaledSubspace F a K.toSubmodule) (hB : Module.finrank F B = t) :
    (Nat.card F ^ Module.finrank F K - 1) *
        Nat.card {W : Submodule K E // Module.finrank K W = 1 ∧ W ≤ subfieldSpan K (U ⊔ B)} ≤
      Nat.card F ^ (Module.finrank F K * (t + 1)) - 1 := by
  have hsum : (∑ j ∈ Finset.range (t + 1), Nat.card F ^ (Module.finrank F K * j)) *
      (Nat.card F ^ Module.finrank F K - 1) =
      Nat.card F ^ (Module.finrank F K * (t + 1)) - 1 := by
    have hq := qBinom_one_right_mul_sub_one (Nat.card F ^ Module.finrank F K) (t + 1)
    rw [qBinom_one_right, ← pow_mul] at hq
    simpa only [pow_mul] using hq
  calc (Nat.card F ^ Module.finrank F K - 1) *
          Nat.card {W : Submodule K E // Module.finrank K W = 1 ∧ W ≤ subfieldSpan K (U ⊔ B)}
      ≤ (Nat.card F ^ Module.finrank F K - 1) *
          ∑ j ∈ Finset.range (t + 1), Nat.card F ^ (Module.finrank F K * j) :=
        Nat.mul_le_mul_left _ (natCard_finrank_K_one_le_subfieldSpan hU hB)
    _ = Nat.card F ^ (Module.finrank F K * (t + 1)) - 1 := by rw [mul_comm, hsum]

end FullExpansionListSize

/-! ### 3. Expand and Reduce decoder, Algorithm 1 iteration, and parameter bounds -/

section ExpandReduceDefs

variable (F : Type*) {E ι κ : Type*} [Field F] [Field E] [Algebra F E]

/-- The Expand and Reduce (ER) decoding operator: expand $R$ by $x$ and reduce by $y$. -/
def erDecode (R : Submodule F E) (x : ι → E) (y : κ → E) : Submodule F E :=
  reduceSubspace F (expandSubspace F R x) y

/-- Single iterative reduction step
$\mathrm{Res} \mapsto \mathrm{Res} \cap z R_{\mathrm{exp}}$. -/
def erIterStep (Rexp res : Submodule F E) (z : E) : Submodule F E :=
  res ⊓ scaledSubspace F z Rexp

/-- Bounded iterative reduction loop starting from $R_{\mathrm{exp}}$ along
$z : \mathrm{Fin}\,m \to E$. -/
def erIter (Rexp : Submodule F E) : ∀ {m : ℕ}, (Fin m → E) → Submodule F E
  | 0, _ => Rexp
  | m + 1, z => erIterStep F Rexp (erIter Rexp (Fin.init z)) (z (Fin.last m))

end ExpandReduceDefs

section ExpandReduceAlgorithm

variable {F E ι κ : Type*} [Field F] [Field E] [Algebra F E]

/-- Definitional expansion of `erDecode`. -/
lemma erDecode_def (R : Submodule F E) (x : ι → E) (y : κ → E) :
    erDecode F R x y = reduceSubspace F (expandSubspace F R x) y := by rfl

/-- Membership characterization for `erDecode`. -/
@[simp, grind =] lemma mem_erDecode_iff {R : Submodule F E} {x : ι → E} {y : κ → E} {v : E} :
    v ∈ erDecode F R x y ↔ v ∈ reduceSubspace F (expandSubspace F R x) y := by rfl

/-- Ceiling division $\lceil a / b \rceil$ on natural numbers (evaluating to $0$ when $b = 0$). -/
def erCeilDiv (a b : ℕ) : ℕ := (a + b - 1) / b

/-- Definitional expansion of `erCeilDiv`. -/
lemma erCeilDiv_def (a b : ℕ) : erCeilDiv a b = (a + b - 1) / b := by rfl

/-- Bridge between `erCeilDiv a b` and rational ceiling $\lceil a / b \rceil$ for $b > 0$. -/
theorem erCeilDiv_eq_intCeil {a b : ℕ} (hb : 0 < b) :
    (erCeilDiv a b : ℤ) = Int.ceil ((a : ℚ) / (b : ℚ)) := by
  symm; rw [Int.ceil_eq_iff]
  have hbQ : (0 : ℚ) < (b : ℚ) := by exact_mod_cast hb
  rw [lt_div_iff₀ hbQ, div_le_iff₀ hbQ, sub_mul, one_mul, erCeilDiv_def]
  have hmod : (b : ℚ) * (((a + b - 1) / b : ℕ) : ℚ) + (((a + b - 1) % b : ℕ) : ℚ) =
      ((a + b - 1 : ℕ) : ℚ) := by exact_mod_cast Nat.div_add_mod (a + b - 1) b
  have hlt : (((a + b - 1) % b : ℕ) : ℚ) + 1 ≤ (b : ℚ) := by
    exact_mod_cast Nat.mod_lt (a + b - 1) hb
  have hnn : (0 : ℚ) ≤ (((a + b - 1) % b : ℕ) : ℚ) := Nat.cast_nonneg _
  have hab : ((a + b - 1 : ℕ) : ℚ) = (a : ℚ) + (b : ℚ) - 1 := by
    have : 1 ≤ a + b := by omega
    rw [Nat.cast_sub this, Nat.cast_add, Nat.cast_one]
  simp only [Int.cast_natCast]
  constructor <;> nlinarith

/-- When $b \nmid a$ ($b > 0$), $\lceil a / b \rceil - 1 = \lfloor a / b \rfloor$. -/
theorem erCeilDiv_sub_one_eq_div_of_not_dvd {a b : ℕ} (hb : 0 < b) (hndvd : ¬ b ∣ a) :
    erCeilDiv a b - 1 = a / b := by
  rw [erCeilDiv_def]
  have hpos : 0 < a % b := Nat.pos_of_ne_zero fun h ↦ hndvd (Nat.dvd_of_mod_eq_zero h)
  have hlt : a % b < b := Nat.mod_lt a hb
  have h1 : a + b - 1 = b * (a / b + 1) + (a % b - 1) := by
    have := Nat.div_add_mod a b; rw [mul_add, mul_one]; omega
  rw [h1, Nat.mul_add_div hb, Nat.div_eq_of_lt (by omega : a % b - 1 < b), add_zero,
    Nat.add_sub_cancel]

/-- When $b \mid a$ with $a, b > 0$, $\lceil a / b \rceil - 1 < \lfloor a / b \rfloor$. -/
theorem erCeilDiv_sub_one_lt_div_of_dvd {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hdvd : b ∣ a) :
    erCeilDiv a b - 1 < a / b := by
  rw [erCeilDiv_def]; rcases hdvd with ⟨q, rfl⟩
  have hq : 0 < q := Nat.pos_of_mul_pos_left ha
  have h1 : b * q + b - 1 = b * q + (b - 1) := by omega
  rw [h1, Nat.mul_add_div hb, Nat.div_eq_of_lt (by omega : b - 1 < b),
    Nat.mul_div_cancel_left q hb]; omega

/-- For all natural numbers $a, b$, $\lceil a / b \rceil - 1 \le \lfloor a / b \rfloor$. -/
theorem erCeilDiv_sub_one_le_div (a b : ℕ) : erCeilDiv a b - 1 ≤ a / b := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp [erCeilDiv_def]
  · rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp [erCeilDiv_def, Nat.div_eq_of_lt (by omega : b - 1 < b)]
    · by_cases hdvd : b ∣ a
      · exact (erCeilDiv_sub_one_lt_div_of_dvd ha hb hdvd).le
      · exact (erCeilDiv_sub_one_eq_div_of_not_dvd hb hdvd).le

/-- Strict-product characterization of `erCeilDiv a b - 1` when $a, b > 0$:
$s \le \lceil a / b \rceil - 1 \iff s \cdot b < a$. -/
theorem le_erCeilDiv_sub_one_iff_mul_lt {a b s : ℕ} (ha : 0 < a) (hb : 0 < b) :
    s ≤ erCeilDiv a b - 1 ↔ s * b < a := by
  rw [erCeilDiv_def]
  have hpos : 1 ≤ (a + b - 1) / b := (Nat.le_div_iff_mul_le hb).mpr (by omega)
  constructor
  · intro hs; have h2 := (Nat.le_div_iff_mul_le hb).mp (by omega : s + 1 ≤ (a + b - 1) / b)
    rw [add_mul, one_mul] at h2; omega
  · intro hlt
    have h2 : s + 1 ≤ (a + b - 1) / b :=
      (Nat.le_div_iff_mul_le hb).mpr (by rw [add_mul, one_mul]; omega)
    omega

/-- The maximal expansion length $\mathrm{MaxExp}$ used in the ER decoding algorithm. -/
def erMaxExp (n r k dimR : ℕ) : ℕ :=
  min (erCeilDiv (n - r + 1 - k) (dimR - 2) - 1) (k - 1)

/-- Definitional expansion of `erMaxExp`. -/
lemma erMaxExp_def (n r k dimR : ℕ) :
    erMaxExp n r k dimR = min (erCeilDiv (n - r + 1 - k) (dimR - 2) - 1) (k - 1) := by rfl

/-- `erMaxExp` never exceeds $k - 1$. -/
lemma erMaxExp_le_sub_one (n r k dimR : ℕ) : erMaxExp n r k dimR ≤ k - 1 := min_le_right _ _

/-- `erMaxExp` never exceeds $\lceil (n - r + 1 - k) / (\dim R - 2) \rceil - 1$. -/
lemma erMaxExp_le_erCeilDiv_sub_one (n r k dimR : ℕ) :
    erMaxExp n r k dimR ≤ erCeilDiv (n - r + 1 - k) (dimR - 2) - 1 := min_le_left _ _

/-- Definitional expansion of `erIterStep`. -/
lemma erIterStep_def (Rexp res : Submodule F E) (z : E) :
    erIterStep F Rexp res z = res ⊓ scaledSubspace F z Rexp := by rfl

/-- Each iterative reduction step is non-increasing. -/
lemma erIterStep_le (Rexp res : Submodule F E) (z : E) :
    erIterStep F Rexp res z ≤ res := inf_le_left

/-- Base case of `erIter` at zero iterations. -/
@[simp, grind =] lemma erIter_zero (Rexp : Submodule F E) (z : Fin 0 → E) :
    erIter F Rexp z = Rexp := by rfl

/-- Inductive step of `erIter`. -/
lemma erIter_succ (Rexp : Submodule F E) {m : ℕ} (z : Fin (m + 1) → E) :
    erIter F Rexp z = erIterStep F Rexp (erIter F Rexp (Fin.init z)) (z (Fin.last m)) := by rfl

/-- Iterating $m$ reduction steps computes
$R_{\mathrm{exp}} \cap f_{\mathrm{red}}(R_{\mathrm{exp}}, z)$. -/
theorem erIter_eq_inf_reduceSubspace (Rexp : Submodule F E) :
    ∀ {m : ℕ} (z : Fin m → E), erIter F Rexp z = Rexp ⊓ reduceSubspace F Rexp z
  | 0, z => by rw [erIter_zero, reduceSubspace_def]; simp
  | m + 1, z => by
      rw [erIter_succ, erIterStep_def, erIter_eq_inf_reduceSubspace Rexp (Fin.init z), inf_assoc,
        ← reduceSubspace_snoc, Fin.snoc_init_self]

/-- Iterating $m$ reduction steps along $z$ coincides with `reduceSubspace` along
`Fin.cons 1 z`. -/
theorem erIter_eq_reduceSubspace_cons (Rexp : Submodule F E) {m : ℕ} (z : Fin m → E) :
    erIter F Rexp z = reduceSubspace F Rexp (Fin.cons 1 z) := by
  rw [erIter_eq_inf_reduceSubspace]; ext v
  simp only [Submodule.mem_inf, mem_reduceSubspace_iff, Fin.forall_fin_succ, Fin.cons_zero,
    Fin.cons_succ, scaledSubspace_one]

/-- Every iterate of the ER reduction loop contains $\mathrm{Core}_K(R_{\mathrm{exp}})$ when the
reduction scalars lie in $K^\times$. -/
lemma subfieldCore_le_erIter {K : IntermediateField F E} (Rexp : Submodule F E) {m : ℕ}
    {z : Fin m → E} (hz : ∀ i, z i ∈ K ∧ z i ≠ 0) :
    subfieldCore K Rexp ≤ erIter F Rexp z := by
  rw [erIter_eq_reduceSubspace_cons]
  exact subfieldCore_le_reduceSubspace Rexp (Fin.cases ⟨K.one_mem, one_ne_zero⟩ hz)

/-- When the inverses of $(1, z_0, \ldots, z_{m-1})$ span $K$ over $F$, the iterative reduction
loop reaches $\mathrm{Core}_K(R_{\mathrm{exp}})$. -/
theorem erIter_eq_subfieldCore {K : IntermediateField F E} (Rexp : Submodule F E) {m : ℕ}
    {z : Fin m → E} (hz : ∀ i, z i ∈ K ∧ z i ≠ 0)
    (hspan : Submodule.span F (Set.range (fun i : Fin (m + 1) ↦ (Fin.cons (1 : E) z i)⁻¹)) =
      K.toSubmodule) :
    erIter F Rexp z = subfieldCore K Rexp := by
  rw [erIter_eq_reduceSubspace_cons]
  exact reduceSubspace_eq_subfieldCore Rexp (Fin.cases ⟨K.one_mem, one_ne_zero⟩ hz) hspan

/-- Composing expansion by $x$ with iterative reduction along $z$ equals `erDecode` with
reduction tuple `Fin.cons 1 z`. -/
lemma erIter_expandSubspace_eq_erDecode (R : Submodule F E) (x : ι → E) {m : ℕ} (z : Fin m → E) :
    erIter F (expandSubspace F R x) z = erDecode F R x (Fin.cons 1 z) :=
  erIter_eq_reduceSubspace_cons (expandSubspace F R x) z

/-- If $\mathrm{Core}_K(R_{\mathrm{exp}})$ has $F$-dimension strictly exceeding $\dim_F K$, then
every iterate of the reduction loop over $K^\times$ also has $F$-dimension exceeding
$\dim_F K$. -/
theorem finrank_erIter_gt_of_finrank_subfieldCore_gt [FiniteDimensional F E]
    {K : IntermediateField F E} (Rexp : Submodule F E) {m : ℕ} {z : Fin m → E}
    (hz : ∀ i, z i ∈ K ∧ z i ≠ 0)
    (hgt : Module.finrank F K < Module.finrank F (subfieldCore K Rexp)) :
    Module.finrank F K < Module.finrank F (erIter F Rexp z) :=
  lt_of_lt_of_le hgt (Submodule.finrank_mono (subfieldCore_le_erIter Rexp hz))

/-- Deterministic ER recovery: if $U$ expands to $a K$ under $x$,
$\mathrm{Core}_K(a K \sqcup f_{\mathrm{exp}}(B, x)) = a K$, and $y$ is a valid reduction tuple in
$K^\times$, then `erDecode F (U ⊔ B) x y = a K`. -/
theorem erDecode_eq_scaledSubspace {K : IntermediateField F E} {a : E} {U B : Submodule F E}
    {x : ι → E} {y : κ → E}
    (hexpU : expandSubspace F U x = scaledSubspace F a K.toSubmodule)
    (hcore : subfieldCore K (scaledSubspace F a K.toSubmodule ⊔ expandSubspace F B x) =
      scaledSubspace F a K.toSubmodule)
    (hy : ∀ j, y j ∈ K ∧ y j ≠ 0)
    (hspan : Submodule.span F (Set.range (fun j ↦ (y j)⁻¹)) = K.toSubmodule) :
    erDecode F (U ⊔ B) x y = scaledSubspace F a K.toSubmodule := by
  rw [erDecode_def, expandSubspace_sup, hexpU, reduceSubspace_eq_subfieldCore _ hy hspan, hcore]

/-- Deterministic ER recovery under $(\pi_a(\boldsymbol{\mathcal{D}}), k - 1)$-evasiveness of the
quotient image of $f_{\mathrm{exp}}(B, x)$. -/
theorem erDecode_eq_scaledSubspace_of_isEvasive [FiniteDimensional F E]
    {K : IntermediateField F E} {a : E} (ha : a ≠ 0) {U B : Submodule F E}
    {x : ι → E} {y : κ → E}
    (hexpU : expandSubspace F U x = scaledSubspace F a K.toSubmodule)
    (hev : IsEvasive (quotientDesarguesianSpread K a) (Module.finrank F K - 1)
      ((expandSubspace F B x).map (quotientMap K a)))
    (hy : ∀ j, y j ∈ K ∧ y j ≠ 0)
    (hspan : Submodule.span F (Set.range (fun j ↦ (y j)⁻¹)) = K.toSubmodule) :
    erDecode F (U ⊔ B) x y = scaledSubspace F a K.toSubmodule :=
  erDecode_eq_scaledSubspace hexpU
    ((subfieldCore_sup_scaledSubspace_eq_iff_isEvasive ha _).mpr hev) hy hspan

/-- If $U' \le a K$, $\mathrm{Core}_K(a K \sqcup B') = a K$, and $a K \not\le U' \sqcup B'$,
then $\mathrm{Core}_K(U' \sqcup B') = \{0\}$. -/
theorem subfieldCore_sup_eq_bot_of_not_le {K : IntermediateField F E} {a : E} (ha : a ≠ 0)
    {U' B' : Submodule F E} (hU' : U' ≤ scaledSubspace F a K.toSubmodule)
    (hcore : subfieldCore K (scaledSubspace F a K.toSubmodule ⊔ B') =
      scaledSubspace F a K.toSubmodule)
    (hnotle : ¬ (scaledSubspace F a K.toSubmodule ≤ U' ⊔ B')) :
    subfieldCore K (U' ⊔ B') = ⊥ := by
  by_contra hne
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hmono : subfieldCore K (U' ⊔ B') ≤
      subfieldCore K (scaledSubspace F a K.toSubmodule ⊔ B') := fun v hv ↦
    mem_subfieldCore_iff.mpr fun c hc0 hcK ↦
      scaledSubspace_mono c (sup_le_sup_right hU' B') (mem_subfieldCore_iff.mp hv c hc0 hcK)
  have hweq := (scaledSubspace_toSubmodule_eq_iff_mem hw0 ha).mpr (hcore ▸ hmono hw)
  apply hnotle
  rw [← hweq, scaledSubspace_toSubmodule_eq_span K w]
  have hle : Submodule.span K ({w} : Set E) ≤ subfieldCoreK K (U' ⊔ B') :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (mem_subfieldCoreK_iff.mpr hw))
  exact le_subfieldCore_iff.mp (by rw [← restrictScalars_subfieldCoreK]; exact fun v hv ↦ hle hv)

/-- If $U \le a K$, $x : \mathrm{Fin}\,s \to E$ has entries in $K$, and $s \dim_F U < \dim_F K$,
then $f_{\mathrm{exp}}(U, x) < a K$. -/
theorem expandSubspace_lt_scaledSubspace_of_mul_lt [FiniteDimensional F E]
    {K : IntermediateField F E} {a : E} (ha : a ≠ 0) {U : Submodule F E}
    (hU : U ≤ scaledSubspace F a K.toSubmodule) {s : ℕ} {x : Fin s → E}
    (hxK : ∀ i, x i ∈ K) (hlt : s * Module.finrank F U < Module.finrank F K) :
    expandSubspace F U x < scaledSubspace F a K.toSubmodule := by
  refine lt_of_le_of_ne (expandSubspace_le_scaledSubspace_toSubmodule hU hxK) fun heq ↦ ?_
  have hdim := finrank_expandSubspace_le_mul U x
  rw [heq, finrank_scaledSubspace_toSubmodule ha, Fintype.card_fin] at hdim; omega

/-- Deterministic ER failure (Case 2): if $f_{\mathrm{exp}}(U, x) < a K$, $f_{\mathrm{exp}}(B, x)$
is disjoint from $a K$ with $\mathrm{Core}_K(a K \sqcup f_{\mathrm{exp}}(B, x)) = a K$, and $y$ is
a valid reduction tuple in $K^\times$, then `erDecode F (U ⊔ B) x y = ⊥`. -/
theorem erDecode_eq_bot_of_strict {K : IntermediateField F E} {a : E} (ha : a ≠ 0)
    {U B : Submodule F E} {x : ι → E} {y : κ → E}
    (hstrict : expandSubspace F U x < scaledSubspace F a K.toSubmodule)
    (hdisj : Disjoint (scaledSubspace F a K.toSubmodule) (expandSubspace F B x))
    (hcore : subfieldCore K (scaledSubspace F a K.toSubmodule ⊔ expandSubspace F B x) =
      scaledSubspace F a K.toSubmodule)
    (hy : ∀ j, y j ∈ K ∧ y j ≠ 0)
    (hspan : Submodule.span F (Set.range (fun j ↦ (y j)⁻¹)) = K.toSubmodule) :
    erDecode F (U ⊔ B) x y = ⊥ := by
  rw [erDecode_def, expandSubspace_sup, reduceSubspace_eq_subfieldCore _ hy hspan]
  refine subfieldCore_sup_eq_bot_of_not_le ha hstrict.le hcore fun hle ↦ ?_
  have hinf := inf_sup_eq_left_of_disjoint hstrict.le hdisj
  rw [inf_eq_left.mpr hle] at hinf; exact hstrict.ne hinf.symm

/-- Maximum interference dimension $\hat{b} = \max\{\dim_F(R \cap x K) \mid x \in E^\times,\,
a K \cap x K = \{0\}\}$. -/
noncomputable def maxInterferenceDim (K : IntermediateField F E) (a : E)
    (R : Submodule F E) : ℕ :=
  sSup {d : ℕ | ∃ x : E, x ≠ 0 ∧
    Disjoint (scaledSubspace F a K.toSubmodule) (scaledSubspace F x K.toSubmodule) ∧
    Module.finrank F ↥(R ⊓ scaledSubspace F x K.toSubmodule) = d}

/-- Definitional expansion of `maxInterferenceDim`. -/
lemma maxInterferenceDim_def (K : IntermediateField F E) (a : E) (R : Submodule F E) :
    maxInterferenceDim K a R =
      sSup {d : ℕ | ∃ x : E, x ≠ 0 ∧
        Disjoint (scaledSubspace F a K.toSubmodule) (scaledSubspace F x K.toSubmodule) ∧
        Module.finrank F ↥(R ⊓ scaledSubspace F x K.toSubmodule) = d} := by rfl

/-- Every interference intersection $R \cap x K$ with $a K \cap x K = \{0\}$ has dimension at most
`maxInterferenceDim K a R`. -/
theorem finrank_inf_scaledSubspace_le_maxInterferenceDim [FiniteDimensional F E]
    (K : IntermediateField F E) (a : E) (R : Submodule F E) {x : E} (hx : x ≠ 0)
    (hdisj : Disjoint (scaledSubspace F a K.toSubmodule) (scaledSubspace F x K.toSubmodule)) :
    Module.finrank F ↥(R ⊓ scaledSubspace F x K.toSubmodule) ≤ maxInterferenceDim K a R := by
  rw [maxInterferenceDim_def]
  refine le_csSup ⟨Module.finrank F R, ?_⟩ ⟨x, hx, hdisj, rfl⟩
  rintro d ⟨z, _, _, rfl⟩; exact Submodule.finrank_mono inf_le_left

/-- When $\dim_K E \ge 2$, the maximum interference dimension $\hat{b}$ is attained by some
codeword $x K$ disjoint from $a K$. -/
theorem exists_finrank_inf_eq_maxInterferenceDim [FiniteDimensional F E]
    (K : IntermediateField F E) (a : E) (R : Submodule F E) (hr : 2 ≤ Module.finrank K E) :
    ∃ x : E, x ≠ 0 ∧
      Disjoint (scaledSubspace F a K.toSubmodule) (scaledSubspace F x K.toSubmodule) ∧
      Module.finrank F ↥(R ⊓ scaledSubspace F x K.toSubmodule) = maxInterferenceDim K a R := by
  let S : Set ℕ := {d : ℕ | ∃ x : E, x ≠ 0 ∧
    Disjoint (scaledSubspace F a K.toSubmodule) (scaledSubspace F x K.toSubmodule) ∧
    Module.finrank F ↥(R ⊓ scaledSubspace F x K.toSubmodule) = d}
  have hne : S.Nonempty := by
    have hnot_top : Submodule.span K ({a} : Set E) ≠ ⊤ := fun htop ↦ by
      have hdim := congrArg (fun M : Submodule K E ↦ Module.finrank K M) htop
      rw [finrank_top] at hdim
      have hle : Module.finrank K (Submodule.span K ({a} : Set E)) ≤ 1 := by
        by_cases ha0 : a = 0
        · rw [ha0, Submodule.span_zero_singleton, finrank_bot]; exact Nat.zero_le 1
        · rw [finrank_span_singleton ha0]
      omega
    obtain ⟨x, hx⟩ : ∃ x : E, x ∉ Submodule.span K ({a} : Set E) := by
      by_contra h; push Not at h; exact hnot_top (eq_top_iff.mpr fun x _ ↦ h x)
    have hx0 : x ≠ 0 := fun h0 ↦ hx (h0 ▸ Submodule.zero_mem _)
    have hdisj :
        Disjoint (scaledSubspace F a K.toSubmodule) (scaledSubspace F x K.toSubmodule) := by
      by_cases ha0 : a = 0
      · rw [ha0, scaledSubspace_zero]; exact disjoint_bot_left
      · exact (scaledSubspace_toSubmodule_eq_or_disjoint (K := K) ha0 hx0).resolve_left fun h ↦ by
          have hxmem : x ∈ scaledSubspace F a K.toSubmodule :=
            h ▸ self_mem_scaledSubspace_toSubmodule K x
          rw [scaledSubspace_toSubmodule_eq_span K a] at hxmem; exact hx hxmem
    exact ⟨_, x, hx0, hdisj, rfl⟩
  exact Nat.sSup_mem hne ⟨Module.finrank F R, by
    rintro d ⟨z, _, _, rfl⟩; exact Submodule.finrank_mono inf_le_left⟩

/-- If $s \hat{b} < k$, then no interference intersection $R \cap x K$ ($a K \cap x K = \{0\}$)
expands to $F$-dimension $k$ under an $s$-tuple $y$. -/
theorem finrank_expandSubspace_inf_lt_of_mul_maxInterferenceDim_lt [FiniteDimensional F E]
    (K : IntermediateField F E) (a : E) (R : Submodule F E) {s : ℕ}
    (hsb : s * maxInterferenceDim K a R < Module.finrank F K) (y : Fin s → E)
    {x : E} (hx : x ≠ 0)
    (hdisj : Disjoint (scaledSubspace F a K.toSubmodule) (scaledSubspace F x K.toSubmodule)) :
    Module.finrank F (expandSubspace F (R ⊓ scaledSubspace F x K.toSubmodule) y) <
      Module.finrank F K := by
  have h1 := finrank_expandSubspace_le_mul (R ⊓ scaledSubspace F x K.toSubmodule) y
  rw [Fintype.card_fin] at h1
  exact lt_of_le_of_lt (h1.trans (Nat.mul_le_mul_left s
    (finrank_inf_scaledSubspace_le_maxInterferenceDim K a R hx hdisj))) hsb

/-- If $s \hat{b} < k$ and $y : \mathrm{Fin}\,s \to E$ has entries in $K$, then
$f_{\mathrm{exp}}(R \cap x K, y) < x K$ for every $x \neq 0$ with $a K \cap x K = \{0\}$. -/
theorem expandSubspace_inf_lt_of_mul_maxInterferenceDim_lt [FiniteDimensional F E]
    (K : IntermediateField F E) (a : E) (R : Submodule F E) {s : ℕ}
    (hsb : s * maxInterferenceDim K a R < Module.finrank F K) {y : Fin s → E}
    (hyK : ∀ i, y i ∈ K) {x : E} (hx : x ≠ 0)
    (hdisj : Disjoint (scaledSubspace F a K.toSubmodule) (scaledSubspace F x K.toSubmodule)) :
    expandSubspace F (R ⊓ scaledSubspace F x K.toSubmodule) y <
      scaledSubspace F x K.toSubmodule :=
  expandSubspace_lt_scaledSubspace_of_mul_lt hx inf_le_right hyK (lt_of_le_of_lt
    (Nat.mul_le_mul_left s (finrank_inf_scaledSubspace_le_maxInterferenceDim K a R hx hdisj)) hsb)

/-- Equivalence between $s t + k \le n - r + 1$ and $s \le \lfloor (n - r + 1 - k) / t \rfloor$
for $k \le n - r + 1$ and $t > 0$. -/
theorem mul_add_le_iff_le_div {n r k s t : ℕ} (hk : k ≤ n - r + 1) (ht : 0 < t) :
    s * t + k ≤ n - r + 1 ↔ s ≤ (n - r + 1 - k) / t := by
  rw [Nat.le_div_iff_mul_le ht]; omega

/-- Any $s \le \mathrm{erMaxExp}(n, r, k, \dim R)$ with $\dim R = (k - d) + t$, $2 \le k - d$,
$t > 0$, and $k < n - r + 1$ satisfies $s t < n - r + 1 - k$. -/
theorem mul_lt_of_le_erMaxExp {n r k d s t dimR : ℕ} (hdimR : dimR = k - d + t)
    (hkd : 2 ≤ k - d) (ht : 0 < t) (hknr : k < n - r + 1) (hs : s ≤ erMaxExp n r k dimR) :
    s * t < n - r + 1 - k := by
  have hlt := (le_erCeilDiv_sub_one_iff_mul_lt (by omega) (by omega)).mp
    (hs.trans (erMaxExp_le_erCeilDiv_sub_one n r k dimR))
  exact lt_of_le_of_lt (Nat.mul_le_mul_left s (by omega : t ≤ dimR - 2)) hlt

/-- Consequence of `mul_lt_of_le_erMaxExp`: $s t + k \le n - r + 1$,
$s \le \lfloor (n - r + 1 - k) / t \rfloor$, and $s \le k - 1$. -/
theorem erMaxExp_bounds {n r k d s t dimR : ℕ} (hdimR : dimR = k - d + t)
    (hkd : 2 ≤ k - d) (ht : 0 < t) (hknr : k < n - r + 1) (hs : s ≤ erMaxExp n r k dimR) :
    s * t + k ≤ n - r + 1 ∧ s ≤ (n - r + 1 - k) / t ∧ s ≤ k - 1 := by
  have hlt := mul_lt_of_le_erMaxExp hdimR hkd ht hknr hs
  have hle : s * t + k ≤ n - r + 1 := by omega
  exact ⟨hle, (mul_add_le_iff_le_div (by omega) ht).mp hle,
    hs.trans (erMaxExp_le_sub_one n r k dimR)⟩

/-- Upper bound chain on $t$ from $s t < n - r + 1 - k$ and $k \le s (k - d)$:
$t \le \lceil (n - r + 1 - k) / s \rceil - 1 \le \lceil (n - r + 1 - k)(k - d) / k \rceil - 1$. -/
theorem le_erCeilDiv_sub_one_of_mul_lt_and_le_mul {n r k d s t : ℕ} (hk : 0 < k) (hs : 0 < s)
    (hlt : s * t < n - r + 1 - k) (hmin : k ≤ s * (k - d)) :
    t ≤ erCeilDiv (n - r + 1 - k) s - 1 ∧
      erCeilDiv (n - r + 1 - k) s - 1 ≤ erCeilDiv ((n - r + 1 - k) * (k - d)) k - 1 := by
  refine ⟨(le_erCeilDiv_sub_one_iff_mul_lt (by omega) hs).mpr (mul_comm t s ▸ hlt),
    Nat.sub_le_sub_right ?_ 1⟩
  have hq : ((n - r + 1 - k : ℕ) : ℚ) / (s : ℚ) ≤
      (((n - r + 1 - k) * (k - d) : ℕ) : ℚ) / (k : ℚ) := by
    rw [div_le_div_iff₀ (by exact_mod_cast hs) (by exact_mod_cast hk)]
    push_cast
    have hminQ : (k : ℚ) ≤ (s : ℚ) * ((k - d : ℕ) : ℚ) := by exact_mod_cast hmin
    nlinarith
  have hceil := Int.ceil_mono hq
  rw [← erCeilDiv_eq_intCeil hs, ← erCeilDiv_eq_intCeil hk] at hceil
  exact_mod_cast hceil

/-- True combined parameter bound from $k \le s(k - d)$ and $s t \le n - r + 1 - k$:
$k t \le (k - d)(n - r + 1 - k)$. -/
theorem mul_le_mul_of_er_bounds {n r k d s t : ℕ} (hmin : k ≤ s * (k - d))
    (hmax : s * t ≤ n - r + 1 - k) :
    k * t ≤ (k - d) * (n - r + 1 - k) := by
  calc k * t ≤ (s * (k - d)) * t := Nat.mul_le_mul_right t hmin
    _ = (k - d) * (s * t) := by ring
    _ ≤ (k - d) * (n - r + 1 - k) := Nat.mul_le_mul_left (k - d) hmax

/-- Strict combined parameter bound from $k \le s(k - d)$, $s t < n - r + 1 - k$, and $d < k$:
$k t < (k - d)(n - r + 1 - k)$. -/
theorem mul_lt_mul_of_er_bounds_strict {n r k d s t : ℕ} (hd : d < k)
    (hmin : k ≤ s * (k - d)) (hmax : s * t < n - r + 1 - k) :
    k * t < (k - d) * (n - r + 1 - k) := by
  calc k * t ≤ (s * (k - d)) * t := Nat.mul_le_mul_right t hmin
    _ = (k - d) * (s * t) := by ring
    _ < (k - d) * (n - r + 1 - k) := Nat.mul_lt_mul_of_pos_left hmax (by omega)

/-- Erratum witness showing $(k, r, n, d, s, t) = (4, 2, 8, 1, 2, 1)$ satisfies $n = k r$,
$k \le s (k - d)$, $s t + k \le n - r + 1$, and $s \le \min\{\lceil(n - r + 1 - k)/t\rceil - 1,
k - 1\}$, yet violates $t < (k - d)(\lfloor (n - r) / k \rfloor - 1)$. -/
theorem er_eq11_counterexample :
    let k := 4; let r := 2; let n := 8; let d := 1; let s := 2; let t := 1
    n = k * r ∧ k ≤ s * (k - d) ∧ s * t + k ≤ n - r + 1 ∧
      s ≤ min (erCeilDiv (n - r + 1 - k) t - 1) (k - 1) ∧
      ¬ (t < (k - d) * ((n - r) / k - 1)) := by decide

/-- Erratum witness for the ER summary bound $(k - d)(\lfloor (n - k) / k \rfloor - 1)$:
it disagrees with $(k - d)(\lfloor (n - r) / k \rfloor - 1)$, fails at $(4, 2, 8, 1, 2, 1)$, and
permits $(k, r, n, d, s, t) = (3, 6, 18, 0, 1, 11)$ even though $s t + k > n - r + 1$. -/
theorem er_table1_counterexample :
    ((3 - 0) * ((18 - 3) / 3 - 1) ≠ (3 - 0) * ((18 - 6) / 3 - 1)) ∧
    (¬ (1 < (4 - 1) * ((8 - 4) / 4 - 1))) ∧
    (18 = 3 * 6 ∧ 3 ≤ 1 * (3 - 0) ∧ 11 < (3 - 0) * ((18 - 3) / 3 - 1) ∧
      ¬ (1 * 11 + 3 ≤ 18 - 6 + 1)) := by decide

end ExpandReduceAlgorithm

/-! ### 4. End-to-end Case 1 and Case 2 ER probability bounds -/

section ERProbabilityBounds

variable {F E κ : Type*} [Field F] [Finite F] [Field E] [Algebra F E] [FiniteDimensional F E]

/-- Case 1 ($k \le s \dim_F U$, $s \le k$) end-to-end expansion and conditional decoding lower
bound over $(K^\times)^s$. -/
theorem prob_erExpansion_and_decode_case1 {K : IntermediateField F E} {a : E} (ha : a ≠ 0)
    {U B : Submodule F E} (hU : U ≤ scaledSubspace F a K.toSubmodule)
    {s : ℕ} (hs : s ≤ Module.finrank F K) (hk : Module.finrank F K ≤ s * Module.finrank F U)
    {y : κ → E} (hy : ∀ j, y j ∈ K ∧ y j ≠ 0)
    (hspan : Submodule.span F (Set.range (fun j ↦ (y j)⁻¹)) = K.toSubmodule) :
    (1 - (Nat.card F : ℚ) ^ (-((s * Module.finrank F U - Module.finrank F K : ℕ) : ℤ))) *
        (∏ i ∈ Finset.Icc (Module.finrank F K - s + 1) (Module.finrank F K),
          (1 - (Nat.card F : ℚ) ^ (-(i : ℤ)))) ≤
      (Nat.card {x : Fin s → {z : K // z ≠ 0} //
          expandSubspace F (U ⊔ B) (fun j ↦ ((x j : K) : E)) =
            scaledSubspace F a K.toSubmodule ⊔
              expandSubspace F B (fun j ↦ ((x j : K) : E)) ∧
          (subfieldCore K (scaledSubspace F a K.toSubmodule ⊔
              expandSubspace F B (fun j ↦ ((x j : K) : E))) =
            scaledSubspace F a K.toSubmodule →
            erDecode F (U ⊔ B) (fun j ↦ ((x j : K) : E)) y =
              scaledSubspace F a K.toSubmodule)} : ℚ) /
        (Nat.card (Fin s → {z : K // z ≠ 0}) : ℚ) := by
  have : FiniteDimensional F K := Submodule.finiteDimensional_of_le (le_top : K.toSubmodule ≤ ⊤)
  have : Finite K := Module.finite_of_finite F
  have hmono :
      Nat.card {x : Fin s → {z : K // z ≠ 0} //
          expandSubspace F U (fun j ↦ ((x j : K) : E)) = scaledSubspace F a K.toSubmodule} ≤
      Nat.card {x : Fin s → {z : K // z ≠ 0} //
          expandSubspace F (U ⊔ B) (fun j ↦ ((x j : K) : E)) =
            scaledSubspace F a K.toSubmodule ⊔
              expandSubspace F B (fun j ↦ ((x j : K) : E)) ∧
          (subfieldCore K (scaledSubspace F a K.toSubmodule ⊔
              expandSubspace F B (fun j ↦ ((x j : K) : E))) =
            scaledSubspace F a K.toSubmodule →
            erDecode F (U ⊔ B) (fun j ↦ ((x j : K) : E)) y =
              scaledSubspace F a K.toSubmodule)} :=
    Nat.card_le_card_of_injective
      (fun x ↦ ⟨x.1, by rw [expandSubspace_sup, x.2],
        fun hcore ↦ erDecode_eq_scaledSubspace x.2 hcore hy hspan⟩)
      fun _ _ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)
  exact (prob_expandSubspace_eq_scaledSubspace_nonzero_tuple ha hU hs hk).trans
    (div_le_div_of_nonneg_right (by exact_mod_cast hmono) (Nat.cast_nonneg _))

/-- Case 1 ($k \le s \dim_F U$, $s \le k$) end-to-end ER success probability lower bound when
every full expansion of $U$ leaves $\mathrm{Core}_K(a K \sqcup f_{\mathrm{exp}}(B, x)) = a K$. -/
theorem prob_erDecode_eq_scaledSubspace_case1 {K : IntermediateField F E} {a : E} (ha : a ≠ 0)
    {U B : Submodule F E} (hU : U ≤ scaledSubspace F a K.toSubmodule)
    {s : ℕ} (hs : s ≤ Module.finrank F K) (hk : Module.finrank F K ≤ s * Module.finrank F U)
    (hcore : ∀ x : Fin s → {z : K // z ≠ 0},
      expandSubspace F U (fun j ↦ ((x j : K) : E)) = scaledSubspace F a K.toSubmodule →
      subfieldCore K (scaledSubspace F a K.toSubmodule ⊔
        expandSubspace F B (fun j ↦ ((x j : K) : E))) = scaledSubspace F a K.toSubmodule)
    {y : κ → E} (hy : ∀ j, y j ∈ K ∧ y j ≠ 0)
    (hspan : Submodule.span F (Set.range (fun j ↦ (y j)⁻¹)) = K.toSubmodule) :
    (1 - (Nat.card F : ℚ) ^ (-((s * Module.finrank F U - Module.finrank F K : ℕ) : ℤ))) *
        (∏ i ∈ Finset.Icc (Module.finrank F K - s + 1) (Module.finrank F K),
          (1 - (Nat.card F : ℚ) ^ (-(i : ℤ)))) ≤
      (Nat.card {x : Fin s → {z : K // z ≠ 0} //
          erDecode F (U ⊔ B) (fun j ↦ ((x j : K) : E)) y =
            scaledSubspace F a K.toSubmodule} : ℚ) /
        (Nat.card (Fin s → {z : K // z ≠ 0}) : ℚ) := by
  have : FiniteDimensional F K := Submodule.finiteDimensional_of_le (le_top : K.toSubmodule ≤ ⊤)
  have : Finite K := Module.finite_of_finite F
  have hmono :
      Nat.card {x : Fin s → {z : K // z ≠ 0} //
          expandSubspace F U (fun j ↦ ((x j : K) : E)) = scaledSubspace F a K.toSubmodule} ≤
      Nat.card {x : Fin s → {z : K // z ≠ 0} //
          erDecode F (U ⊔ B) (fun j ↦ ((x j : K) : E)) y = scaledSubspace F a K.toSubmodule} :=
    Nat.card_le_card_of_injective
      (fun x ↦ ⟨x.1, erDecode_eq_scaledSubspace x.2 (hcore x.1 x.2) hy hspan⟩)
      fun _ _ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)
  exact (prob_expandSubspace_eq_scaledSubspace_nonzero_tuple ha hU hs hk).trans
    (div_le_div_of_nonneg_right (by exact_mod_cast hmono) (Nat.cast_nonneg _))

/-- Case 1 unconditional end-to-end ER success probability lower bound when
$s \dim_F B < \dim_F K$. -/
theorem prob_erDecode_eq_scaledSubspace_case1_of_mul_lt {K : IntermediateField F E} {a : E}
    (ha : a ≠ 0) {U B : Submodule F E} (hU : U ≤ scaledSubspace F a K.toSubmodule)
    {s : ℕ} (hs : s ≤ Module.finrank F K) (hk : Module.finrank F K ≤ s * Module.finrank F U)
    (hB : s * Module.finrank F B < Module.finrank F K)
    {y : κ → E} (hy : ∀ j, y j ∈ K ∧ y j ≠ 0)
    (hspan : Submodule.span F (Set.range (fun j ↦ (y j)⁻¹)) = K.toSubmodule) :
    (1 - (Nat.card F : ℚ) ^ (-((s * Module.finrank F U - Module.finrank F K : ℕ) : ℤ))) *
        (∏ i ∈ Finset.Icc (Module.finrank F K - s + 1) (Module.finrank F K),
          (1 - (Nat.card F : ℚ) ^ (-(i : ℤ)))) ≤
      (Nat.card {x : Fin s → {z : K // z ≠ 0} //
          erDecode F (U ⊔ B) (fun j ↦ ((x j : K) : E)) y =
            scaledSubspace F a K.toSubmodule} : ℚ) /
        (Nat.card (Fin s → {z : K // z ≠ 0}) : ℚ) := by
  refine prob_erDecode_eq_scaledSubspace_case1 ha hU hs hk (fun x _ ↦ ?_) hy hspan
  refine subfieldCore_sup_scaledSubspace_eq_of_finrank_lt ha ?_
  have hdim := finrank_expandSubspace_le_mul B (fun j ↦ ((x j : K) : E))
  rw [Fintype.card_fin] at hdim; exact lt_of_le_of_lt hdim hB

/-- Case 2 ($s \dim_F U < k$, $s \le k$) expansion-failure probability lower bound over
$F$-linearly independent tuples $x : \mathrm{Fin}\,s \to K$. -/
theorem prob_expandSubspace_strict_case2 {K : IntermediateField F E} {a : E} (ha : a ≠ 0)
    {U : Submodule F E} (hU : U ≤ scaledSubspace F a K.toSubmodule) {s : ℕ}
    (hs : s ≤ Module.finrank F K) (hsU : s * Module.finrank F U < Module.finrank F K) :
    1 - (s : ℚ) * (Nat.card F : ℚ) ^
        (-((Module.finrank F K - s * Module.finrank F U : ℕ) : ℤ)) ≤
      (Nat.card {x : Fin s → K // LinearIndependent F x ∧
          Module.finrank F (expandSubspace F U (fun i ↦ (x i : E))) = s * Module.finrank F U ∧
          expandSubspace F U (fun i ↦ (x i : E)) < scaledSubspace F a K.toSubmodule} : ℚ) /
        (Nat.card {x : Fin s → K // LinearIndependent F x} : ℚ) := by
  have : FiniteDimensional F K := Submodule.finiteDimensional_of_le (le_top : K.toSubmodule ≤ ⊤)
  have : Finite K := Module.finite_of_finite F
  have hmono :
      Nat.card {x : Fin s → K // LinearIndependent F x ∧
          Module.finrank F (expandSubspace F U (fun i ↦ (x i : E))) = s * Module.finrank F U} ≤
      Nat.card {x : Fin s → K // LinearIndependent F x ∧
          Module.finrank F (expandSubspace F U (fun i ↦ (x i : E))) = s * Module.finrank F U ∧
          expandSubspace F U (fun i ↦ (x i : E)) < scaledSubspace F a K.toSubmodule} :=
    Nat.card_le_card_of_injective
      (fun x ↦ ⟨x.1, x.2.1, x.2.2,
        expandSubspace_lt_scaledSubspace_of_mul_lt ha hU (fun i ↦ (x.1 i).2) hsU⟩)
      fun _ _ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)
  exact (prob_finrank_expandSubspace_eq_mul_of_linearIndependent ha hU hs hsU.le).trans
    (div_le_div_of_nonneg_right (by exact_mod_cast hmono) (Nat.cast_nonneg _))

/-- Case 2 ($s \dim_F U < k$, $s \le k$) end-to-end ER decoding failure probability
lower bound. -/
theorem prob_erDecode_eq_bot_case2 {K : IntermediateField F E} {a : E} (ha : a ≠ 0)
    {U B : Submodule F E} (hU : U ≤ scaledSubspace F a K.toSubmodule) {s : ℕ}
    (hs : s ≤ Module.finrank F K) (hsU : s * Module.finrank F U < Module.finrank F K)
    (hB : ∀ x : Fin s → K, LinearIndependent F x →
      Disjoint (scaledSubspace F a K.toSubmodule) (expandSubspace F B (fun i ↦ (x i : E))) ∧
      subfieldCore K (scaledSubspace F a K.toSubmodule ⊔
        expandSubspace F B (fun i ↦ (x i : E))) = scaledSubspace F a K.toSubmodule)
    {y : κ → E} (hy : ∀ j, y j ∈ K ∧ y j ≠ 0)
    (hspan : Submodule.span F (Set.range (fun j ↦ (y j)⁻¹)) = K.toSubmodule) :
    1 - (s : ℚ) * (Nat.card F : ℚ) ^
        (-((Module.finrank F K - s * Module.finrank F U : ℕ) : ℤ)) ≤
      (Nat.card {x : Fin s → K // LinearIndependent F x ∧
          erDecode F (U ⊔ B) (fun i ↦ (x i : E)) y = ⊥} : ℚ) /
        (Nat.card {x : Fin s → K // LinearIndependent F x} : ℚ) := by
  have : FiniteDimensional F K := Submodule.finiteDimensional_of_le (le_top : K.toSubmodule ≤ ⊤)
  have : Finite K := Module.finite_of_finite F
  have hmono :
      Nat.card {x : Fin s → K // LinearIndependent F x ∧
          Module.finrank F (expandSubspace F U (fun i ↦ (x i : E))) = s * Module.finrank F U ∧
          expandSubspace F U (fun i ↦ (x i : E)) < scaledSubspace F a K.toSubmodule} ≤
      Nat.card {x : Fin s → K // LinearIndependent F x ∧
          erDecode F (U ⊔ B) (fun i ↦ (x i : E)) y = ⊥} :=
    Nat.card_le_card_of_injective
      (fun x ↦ ⟨x.1, x.2.1, erDecode_eq_bot_of_strict ha x.2.2.2
        (hB x.1 x.2.1).1 (hB x.1 x.2.1).2 hy hspan⟩)
      fun _ _ h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)
  exact (prob_expandSubspace_strict_case2 ha hU hs hsU).trans
    (div_le_div_of_nonneg_right (by exact_mod_cast hmono) (Nat.cast_nonneg _))

end ERProbabilityBounds

/-! ### 5. Subfield Grassmannian and subfield ball subspace codes -/

section SubfieldGrassmannianAndBall

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- The subfield Grassmannian $\mathrm{Gr}_K(i, E)$, viewed as a subspace code of $F$-subspaces
of $E$ arising from $i$-dimensional $K$-subspaces. -/
def subfieldGrassmannian (K : IntermediateField F E) (i : ℕ) : Set (Submodule F E) :=
  {V : Submodule F E | ∃ W : Submodule K E, Module.finrank K W = i ∧ W.restrictScalars F = V}

/-- Definitional expansion of `subfieldGrassmannian`. -/
lemma subfieldGrassmannian_def (K : IntermediateField F E) (i : ℕ) :
    subfieldGrassmannian K i =
      {V : Submodule F E |
        ∃ W : Submodule K E, Module.finrank K W = i ∧ W.restrictScalars F = V} := by rfl

/-- Membership characterization for `subfieldGrassmannian`. -/
@[simp, grind =] lemma mem_subfieldGrassmannian_iff {K : IntermediateField F E} {i : ℕ}
    {V : Submodule F E} :
    V ∈ subfieldGrassmannian K i ↔
      ∃ W : Submodule K E, Module.finrank K W = i ∧ W.restrictScalars F = V := by rfl

/-- For $i = 1$, $\mathrm{Gr}_K(1, E)$ coincides with the Desarguesian spread code
$\boldsymbol{\mathcal{D}}$. -/
theorem subfieldGrassmannian_one_eq_desarguesianSpread (K : IntermediateField F E) :
    subfieldGrassmannian K 1 = desarguesianSpread K := by
  ext V; simp only [mem_subfieldGrassmannian_iff, mem_desarguesianSpread_iff]; constructor
  · rintro ⟨W, hW1, rfl⟩
    obtain ⟨v, hv0, hv_span⟩ := finrank_eq_one_iff'.mp hW1
    let a : E := v.1
    have hW_eq : W = Submodule.span K ({a} : Set E) := le_antisymm
      (fun x hx ↦ let ⟨c, hc⟩ := hv_span ⟨x, hx⟩
        Submodule.mem_span_singleton.mpr ⟨c, congrArg Subtype.val hc⟩)
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr v.2))
    refine ⟨a, fun h0 ↦ hv0 (Subtype.ext h0), ?_⟩
    rw [hW_eq, ← scaledSubspace_toSubmodule_eq_span]
  · rintro ⟨a, ha0, rfl⟩
    exact ⟨Submodule.span K ({a} : Set E), finrank_span_singleton ha0,
      (scaledSubspace_toSubmodule_eq_span K a).symm⟩

private lemma finrank_restrictScalars_eq_mul [FiniteDimensional F E]
    (K : IntermediateField F E) (W : Submodule K E) :
    Module.finrank F (W.restrictScalars F) = Module.finrank K W * Module.finrank F K := by
  have : FiniteDimensional F K := Submodule.finiteDimensional_of_le (le_top : K.toSubmodule ≤ ⊤)
  have hmul := Module.finrank_mul_finrank F K W
  rw [mul_comm] at hmul; exact hmul.symm

/-- Every codeword of $\mathrm{Gr}_K(i, E)$ has constant $F$-dimension $i \dim_F K$. -/
theorem isConstantDimCode_subfieldGrassmannian [FiniteDimensional F E]
    (K : IntermediateField F E) (i : ℕ) :
    IsConstantDimCode (i * Module.finrank F K) (subfieldGrassmannian K i) := by
  rw [isConstantDimCode_iff]; rintro V ⟨W, hW, rfl⟩
  rw [finrank_restrictScalars_eq_mul, hW]

/-- The subfield Grassmannian $\mathrm{Gr}_K(i, E)$ has minimum subspace distance at least
$2 \dim_F K$. -/
theorem isMinDistCode_subfieldGrassmannian [FiniteDimensional F E]
    (K : IntermediateField F E) (i : ℕ) :
    IsMinDistCode (2 * Module.finrank F K) (subfieldGrassmannian K i) := by
  rw [isMinDistCode_iff]; rintro U ⟨W₁, hW₁, rfl⟩ U' ⟨W₂, hW₂, rfl⟩ hne
  have hWne : W₁ ≠ W₂ := fun h ↦ hne (congrArg (Submodule.restrictScalars F) h)
  have hinf_lt : Module.finrank K ↥(W₁ ⊓ W₂) < i := by
    refine lt_of_le_of_ne (hW₁ ▸ Submodule.finrank_mono inf_le_left) fun heq ↦ hWne ?_
    exact (Submodule.eq_of_le_of_finrank_eq inf_le_left (heq.trans hW₁.symm)).symm.trans
      (Submodule.eq_of_le_of_finrank_eq inf_le_right (heq.trans hW₂.symm))
  have hdist := subspaceDist_eq_two_mul_sub_of_finrank_eq
    (U := W₁.restrictScalars F) (U' := W₂.restrictScalars F) (t := i * Module.finrank F K)
    (by rw [finrank_restrictScalars_eq_mul, hW₁]) (by rw [finrank_restrictScalars_eq_mul, hW₂])
  have hinf_eq : W₁.restrictScalars F ⊓ W₂.restrictScalars F = (W₁ ⊓ W₂).restrictScalars F := rfl
  rw [hdist, hinf_eq, finrank_restrictScalars_eq_mul]
  have hsub : Module.finrank F K ≤ i * Module.finrank F K -
      Module.finrank K ↥(W₁ ⊓ W₂) * Module.finrank F K := by
    rw [← Nat.sub_mul]; exact Nat.le_mul_of_pos_left _ (by omega)
  omega

/-- Cardinality of $\mathrm{Gr}_K(i, E)$: $|\mathrm{Gr}_K(i, E)| = \binom{\dim_K E}{i}_{q^k}$. -/
theorem ncard_subfieldGrassmannian [Finite F] [FiniteDimensional F E]
    (K : IntermediateField F E) (i : ℕ) :
    (subfieldGrassmannian K i).ncard =
      qBinom (Nat.card F ^ Module.finrank F K) (Module.finrank K E) i := by
  have : FiniteDimensional F K := Submodule.finiteDimensional_of_le (le_top : K.toSubmodule ≤ ⊤)
  have : Finite K := Module.finite_of_finite F
  have hcardK : Nat.card K = Nat.card F ^ Module.finrank F K := by
    cases nonempty_fintype F; cases nonempty_fintype K
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Module.card_eq_pow_finrank (K := F) (V := K)]
  have hbij : subfieldGrassmannian K i =
      (Submodule.restrictScalars F) '' {W : Submodule K E | Module.finrank K W = i} := by
    ext V; simp [subfieldGrassmannian_def]
  rw [hbij, Set.ncard_image_of_injective _ (Submodule.restrictScalars_injective F K E),
    ← Nat.card_coe_set_eq]
  change Nat.card {W : Submodule K E // Module.finrank K W = i} = _
  rw [Submodule.natCard_finrank_eq, hcardK]

private lemma qBinom_eq_prod_rat {Q : ℚ} (hQ : 1 < Q) (r : ℕ) :
    ∀ {i : ℕ}, i ≤ r →
      (qBinom Q r i : ℚ) =
        ∏ j ∈ Finset.range i, ((Q ^ r - Q ^ j) / (Q ^ i - Q ^ j))
  | 0, _ => by simp [qBinom_zero_right]
  | i + 1, hi => by
      have hQ0 : Q ≠ 0 := by linarith
      have hQi1 : Q ^ (i + 1) - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt (one_lt_pow₀ hQ (by omega)))
      have hnum : ∏ j ∈ Finset.range (i + 1), (Q ^ r - Q ^ j) =
          (∏ j ∈ Finset.range i, (Q ^ r - Q ^ j)) * Q ^ i * (Q ^ (r - i) - 1) := by
        rw [Finset.prod_range_succ, mul_assoc]; congr 1
        rw [mul_sub, mul_one, ← pow_add, show i + (r - i) = r by omega]
      have hden : ∏ j ∈ Finset.range (i + 1), (Q ^ (i + 1) - Q ^ j) =
          (Q ^ (i + 1) - 1) * Q ^ i * ∏ j ∈ Finset.range i, (Q ^ i - Q ^ j) := by
        rw [Finset.prod_range_succ', pow_zero, mul_comm, mul_assoc]; congr 1
        rw [Finset.prod_congr rfl fun j _ ↦ by rw [pow_succ', pow_succ', ← mul_sub],
          Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
      have hden_ne : (∏ j ∈ Finset.range i, (Q ^ i - Q ^ j)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j hj ↦
          sub_ne_zero.mpr (ne_of_gt (pow_lt_pow_right₀ hQ (Finset.mem_range.mp hj)))
      rw [Finset.prod_div_distrib, hnum, hden,
        eq_div_of_mul_eq hQi1 (qBinom_mul_pow_sub_one_ring Q r i),
        qBinom_eq_prod_rat hQ r (by omega : i ≤ r), Finset.prod_div_distrib]
      field_simp [hQi1, pow_ne_zero i hQ0, hden_ne]

/-- Product formula for the cardinality of $\mathrm{Gr}_K(i, E)$ when $i \le \dim_K E$:
$|\mathrm{Gr}_K(i, E)| = \prod_{j=0}^{i-1} \frac{q^n - q^{jk}}{q^{ik} - q^{jk}}$. -/
theorem ncard_subfieldGrassmannian_eq_prod [Finite F] [FiniteDimensional F E]
    (K : IntermediateField F E) {i : ℕ} (hi : i ≤ Module.finrank K E) :
    ((subfieldGrassmannian K i).ncard : ℚ) =
      ∏ j ∈ Finset.range i,
        (((Nat.card F : ℚ) ^ Module.finrank F E -
            (Nat.card F : ℚ) ^ (j * Module.finrank F K)) /
          ((Nat.card F : ℚ) ^ (i * Module.finrank F K) -
            (Nat.card F : ℚ) ^ (j * Module.finrank F K))) := by
  have : FiniteDimensional F K := Submodule.finiteDimensional_of_le (le_top : K.toSubmodule ≤ ⊤)
  have hQ : (1 : ℚ) < ((Nat.card F : ℚ) ^ Module.finrank F K) :=
    one_lt_pow₀ (by exact_mod_cast Finite.one_lt_card (α := F))
      (Module.finrank_pos (R := F) (M := K)).ne'
  have hcast : ((qBinom (Nat.card F ^ Module.finrank F K) (Module.finrank K E) i : ℕ) : ℚ) =
      qBinom ((Nat.card F : ℚ) ^ Module.finrank F K) (Module.finrank K E) i := by
    simpa [Nat.cast_pow] using RingHom.map_qBinom (Nat.castRingHom ℚ)
      (Nat.card F ^ Module.finrank F K) (Module.finrank K E) i
  rw [ncard_subfieldGrassmannian, hcast, qBinom_eq_prod_rat hQ _ hi]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← pow_mul, Module.finrank_mul_finrank F K E, ← pow_mul, ← pow_mul,
    mul_comm (Module.finrank F K) j, mul_comm (Module.finrank F K) i]

/-- Unimodality of the Gaussian binomial coefficient: for $Q > 1$, $\binom{r}{i}_Q$ is maximized
at $i = \lfloor r / 2 \rfloor$. -/
theorem qBinom_le_qBinom_half {Q : ℕ} (hQ : 1 < Q) (r i : ℕ) :
    qBinom Q r i ≤ qBinom Q r (r / 2) := by
  have hmono : ∀ a b : ℕ, a ≤ b → b ≤ r / 2 → qBinom Q r a ≤ qBinom Q r b := by
    intro a b hab
    induction b with
    | zero => intro _; rw [show a = 0 by omega]
    | succ b ih =>
        intro hb; rcases eq_or_lt_of_le hab with rfl | hlt
        · exact le_rfl
        · refine (ih (by omega) (by omega)).trans ?_
          have hpos : 0 < Q ^ (b + 1) - 1 := Nat.sub_pos_of_lt (one_lt_pow₀ hQ (by omega))
          have hpow : Q ^ (b + 1) - 1 ≤ Q ^ (r - b) - 1 :=
            Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) (by omega)) 1
          exact Nat.le_of_mul_le_mul_right
            (qBinom_mul_pow_sub_one Q r b ▸ Nat.mul_le_mul_left _ hpow) hpos
  by_cases hi : i ≤ r / 2
  · exact hmono i (r / 2) hi le_rfl
  · by_cases hir : i ≤ r
    · rw [← qBinom_symm Q hir]; exact hmono (r - i) (r / 2) (by omega) le_rfl
    · rw [qBinom_eq_zero_of_lt Q (by omega)]; exact Nat.zero_le _

/-- Maximal cardinality of $\mathrm{Gr}_K(i, E)$ is achieved at $\lfloor r / 2 \rfloor$
($r = \dim_K E$). -/
theorem ncard_subfieldGrassmannian_le_half [Finite F] [FiniteDimensional F E]
    (K : IntermediateField F E) (i : ℕ) :
    (subfieldGrassmannian K i).ncard ≤
      (subfieldGrassmannian K (Module.finrank K E / 2)).ncard := by
  have : FiniteDimensional F K := Submodule.finiteDimensional_of_le (le_top : K.toSubmodule ≤ ⊤)
  rw [ncard_subfieldGrassmannian, ncard_subfieldGrassmannian]
  exact qBinom_le_qBinom_half (one_lt_pow₀ (Finite.one_lt_card (α := F))
    (Module.finrank_pos (R := F) (M := K)).ne') (Module.finrank K E) i

/-- Symmetry of the maximal cardinality of $\mathrm{Gr}_K(i, E)$ at $\lceil r / 2 \rceil$ and
$\lfloor r / 2 \rfloor$. -/
theorem ncard_subfieldGrassmannian_ceil_half_eq [Finite F] [FiniteDimensional F E]
    (K : IntermediateField F E) :
    (subfieldGrassmannian K ((Module.finrank K E + 1) / 2)).ncard =
      (subfieldGrassmannian K (Module.finrank K E / 2)).ncard := by
  rw [ncard_subfieldGrassmannian, ncard_subfieldGrassmannian,
    show (Module.finrank K E + 1) / 2 = Module.finrank K E - Module.finrank K E / 2 by omega,
    qBinom_symm _ (Nat.div_le_self _ _)]

/-- The subfield ball subspace code
$\mathcal{B}_K(i, E) = \bigcup_{j=1}^{i} \mathrm{Gr}_K(j, E)$. -/
def subfieldBall (K : IntermediateField F E) (i : ℕ) : Set (Submodule F E) :=
  ⋃ j ∈ Set.Icc 1 i, subfieldGrassmannian K j

/-- Definitional expansion of `subfieldBall`. -/
lemma subfieldBall_def (K : IntermediateField F E) (i : ℕ) :
    subfieldBall K i = ⋃ j ∈ Set.Icc 1 i, subfieldGrassmannian K j := by rfl

/-- Membership characterization for `subfieldBall`. -/
@[simp, grind =] lemma mem_subfieldBall_iff {K : IntermediateField F E} {i : ℕ}
    {V : Submodule F E} :
    V ∈ subfieldBall K i ↔
      ∃ j, 1 ≤ j ∧ j ≤ i ∧ V ∈ subfieldGrassmannian K j := by
  simp [subfieldBall_def, and_assoc]

/-- The subfield ball subspace code $\mathcal{B}_K(i, E)$ has minimum subspace distance at least
$\dim_F K$. -/
theorem isMinDistCode_subfieldBall [FiniteDimensional F E]
    (K : IntermediateField F E) (i : ℕ) :
    IsMinDistCode (Module.finrank F K) (subfieldBall K i) := by
  rw [isMinDistCode_iff]; intro U hU U' hU' hne
  rcases mem_subfieldBall_iff.mp hU with ⟨_, _, _, ⟨W₁, _, rfl⟩⟩
  rcases mem_subfieldBall_iff.mp hU' with ⟨_, _, _, ⟨W₂, _, rfl⟩⟩
  have hWne : W₁ ≠ W₂ := fun h ↦ hne (congrArg (Submodule.restrictScalars F) h)
  have hlt : W₁ ⊓ W₂ < W₁ ⊔ W₂ := lt_of_le_of_ne (inf_le_left.trans le_sup_left) fun heq ↦ hWne <|
    (le_antisymm inf_le_left (heq ▸ le_sup_left)).symm.trans
      (le_antisymm inf_le_right (heq ▸ le_sup_right))
  have hdim_lt := Submodule.finrank_lt_finrank_of_lt hlt
  have hsup_eq : W₁.restrictScalars F ⊔ W₂.restrictScalars F = (W₁ ⊔ W₂).restrictScalars F :=
    le_antisymm (sup_le (fun _ hx ↦ Submodule.mem_sup_left hx)
      (fun _ hx ↦ Submodule.mem_sup_right hx)) fun _ hx ↦ by
      rcases Submodule.mem_sup.mp hx with ⟨w₁, hw₁, w₂, hw₂, rfl⟩
      exact Submodule.add_mem_sup hw₁ hw₂
  have hinf_eq : W₁.restrictScalars F ⊓ W₂.restrictScalars F = (W₁ ⊓ W₂).restrictScalars F := rfl
  rw [subspaceDist_def, hsup_eq, hinf_eq, finrank_restrictScalars_eq_mul,
    finrank_restrictScalars_eq_mul, ← Nat.sub_mul]
  exact Nat.le_mul_of_pos_left _ (by omega)

/-- Erratum witness for the subfield Grassmannian cardinality and maximizer over
$\mathbb{F}_2 \subset \mathbb{F}_4 \subset \mathbb{F}_{16}$ ($k = 2, r = 2, n = 4$) and
$\mathbb{F}_2 \subset \mathbb{F}_8 \subset \mathbb{F}_{512}$ ($k = 3, r = 3, n = 9$):
maximal cardinality is achieved at $\lfloor r / 2 \rfloor$, not $\lfloor n / 2 \rfloor$, and
$\binom{n}{i}_{q^k} \neq \binom{r}{i}_{q^k}$. -/
theorem subfieldGrassmannian_max_card_counterexample :
    (∃ K : IntermediateField (ZMod 2) (GaloisField 2 4),
      Module.finrank (ZMod 2) K = 2 ∧
      Module.finrank K (GaloisField 2 4) = 2 ∧
      (subfieldGrassmannian K (Module.finrank (ZMod 2) (GaloisField 2 4) / 2)).ncard <
        (subfieldGrassmannian K (Module.finrank K (GaloisField 2 4) / 2)).ncard ∧
      qBinom (Nat.card (ZMod 2) ^ Module.finrank (ZMod 2) K)
          (Module.finrank (ZMod 2) (GaloisField 2 4)) 1 ≠
        (subfieldGrassmannian K 1).ncard) ∧
    (∃ K : IntermediateField (ZMod 2) (GaloisField 2 9),
      Module.finrank (ZMod 2) K = 3 ∧
      Module.finrank K (GaloisField 2 9) = 3 ∧
      Module.finrank (ZMod 2) (GaloisField 2 9) <
        (Module.finrank (ZMod 2) (GaloisField 2 9) / 2) * Module.finrank (ZMod 2) K ∧
      (subfieldGrassmannian K (Module.finrank (ZMod 2) (GaloisField 2 9) / 2)).ncard = 0 ∧
      0 < (subfieldGrassmannian K (Module.finrank K (GaloisField 2 9) / 2)).ncard ∧
      qBinom (Nat.card (ZMod 2) ^ Module.finrank (ZMod 2) K)
          (Module.finrank (ZMod 2) (GaloisField 2 9)) 1 ≠
        (subfieldGrassmannian K 1).ncard) := by
  constructor
  · have hfin2 : Module.finrank (ZMod 2) (GaloisField 2 2) = 2 :=
      GaloisField.finrank 2 (by decide)
    have hfin4 : Module.finrank (ZMod 2) (GaloisField 2 4) = 4 :=
      GaloisField.finrank 2 (by decide)
    obtain ⟨f⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := ZMod 2) (K := GaloisField 2 2)
      (L := GaloisField 2 4) (by rw [hfin2, hfin4]; exact ⟨2, rfl⟩)
    let K : IntermediateField (ZMod 2) (GaloisField 2 4) := f.fieldRange
    have hK : Module.finrank (ZMod 2) K = 2 :=
      f.equivFieldRange.symm.toLinearEquiv.finrank_eq.trans hfin2
    have hKE : Module.finrank K (GaloisField 2 4) = 2 := by
      have hmul := Module.finrank_mul_finrank (ZMod 2) K (GaloisField 2 4)
      rw [hK, hfin4] at hmul; omega
    refine ⟨K, hK, hKE, ?_, ?_⟩
    · rw [ncard_subfieldGrassmannian, ncard_subfieldGrassmannian, hfin4, hKE, hK, Nat.card_zmod]
      decide
    · rw [ncard_subfieldGrassmannian, hfin4, hKE, hK, Nat.card_zmod]; decide
  · have hfin3 : Module.finrank (ZMod 2) (GaloisField 2 3) = 3 :=
      GaloisField.finrank 2 (by decide)
    have hfin9 : Module.finrank (ZMod 2) (GaloisField 2 9) = 9 :=
      GaloisField.finrank 2 (by decide)
    obtain ⟨f⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := ZMod 2) (K := GaloisField 2 3)
      (L := GaloisField 2 9) (by rw [hfin3, hfin9]; exact ⟨3, rfl⟩)
    let K : IntermediateField (ZMod 2) (GaloisField 2 9) := f.fieldRange
    have hK : Module.finrank (ZMod 2) K = 3 :=
      f.equivFieldRange.symm.toLinearEquiv.finrank_eq.trans hfin3
    have hKE : Module.finrank K (GaloisField 2 9) = 3 := by
      have hmul := Module.finrank_mul_finrank (ZMod 2) K (GaloisField 2 9)
      rw [hK, hfin9] at hmul; omega
    refine ⟨K, hK, hKE, by rw [hfin9, hK]; decide, ?_, ?_, ?_⟩
    · rw [ncard_subfieldGrassmannian, hfin9, hKE, hK, Nat.card_zmod]; decide
    · rw [ncard_subfieldGrassmannian, hKE, hK, Nat.card_zmod]; decide
    · rw [ncard_subfieldGrassmannian, hfin9, hKE, hK, Nat.card_zmod]; decide

end SubfieldGrassmannianAndBall

end Papers.arxiv_2607_16890
