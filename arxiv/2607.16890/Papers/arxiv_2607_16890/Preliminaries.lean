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

public import PaperLib.InformationTheory.Coding.ConstantDimCode
public import PaperLib.LinearAlgebra.Projectivization.Spread
public import Mathlib.FieldTheory.IntermediateField.Basic

/-!
# Preliminaries on Desarguesian Spread Codes, Nearest Neighbour Decoding, and Error Models

This module formalizes Section 2, Subsection 3.1, and Appendix A of
Ermes Franch, Chunlei Li, and Angelica Piccirillo,
*"Decoding Desarguesian spread codes beyond half minimum distance"* (`arXiv:2607.16890v1`):

1. **Scaled subspaces $a\mathcal{W}$ (`scaledSubspace`)**:
   For a field extension $E / F$, an element $a \in E$, and an $F$-subspace
   $\mathcal{W} \le E$, the scaled subspace $a\mathcal{W} = \{a w \mid w \in \mathcal{W}\}$
   is defined as `W.map (LinearMap.mulLeft F a)`, together with its $F$-linear equivalence
   `scaledSubspaceEquiv`, dimension invariance $\dim_F(a\mathcal{W}) = \dim_F \mathcal{W}$ for
   $a \neq 0$, lattice distributivity over $\sqcup$ and $\sqcap$, and stability properties for
   intermediate fields $K = \mathbb{F}_{q^k} \subseteq E = \mathbb{F}_{q^n}$.
2. **Desarguesian spread codes (`desarguesianSpread`)**:
   For an intermediate field $K$ of $E / F$ of degree $k = \dim_F K$, the Desarguesian spread
   code $\boldsymbol{\mathcal{D}} = \{a K \mid a \in E^\times\}$ is proved to satisfy the
   intersection dichotomy ($a K = b K$ or $a K \cap b K = \{0\}$), form a projective spread
   (`Projectivization.IsSpread`) and a constant-dimension $k$, constant-distance $2k$,
   minimum-distance $2k$ subspace code achieving the maximum cardinality
   $|\boldsymbol{\mathcal{D}}| = \mathrm{maxCodeCard}\,F\,E\,k\,(2k) = (q^n - 1) / (q^k - 1)$,
   and partition any received subspace
   $\mathcal{R} = \bigcup_{b \in E^\times} (\mathcal{R} \cap b K)$ with pairwise disjoint nonzero
   parts (Appendix A).
3. **Nearest Neighbour Decoder (`IsNearestNeighbourDecoded`, `IsUniqueNearestNeighbourDecoded`)**:
   Formalization of minimum subspace distance decoding over $\boldsymbol{\mathcal{D}}$,
   existence of a nearest-neighbour decoded codeword, guaranteed unique recovery of the transmitted
   codeword $\mathcal{C}_0 \in \boldsymbol{\mathcal{D}}$ whenever $d_S(\mathcal{R}, \mathcal{C}_0) <
   k$, and the explicit counterexample to uniqueness at half minimum distance $d_S(\mathcal{R},
   a K) = k = 2s$ when $s$ deletions in $a K$ are paired with $s$ insertions from a single distinct
   codeword $b K \neq a K$.
4. **Insertion–deletion error model**:
   For a codeword $\mathcal{C}$ of dimension $k$, a deletion subspace $\mathcal{U} \le \mathcal{C}$
   of dimension $k - d$, and an insertion subspace $\mathcal{B}$ of dimension $t$, the received
   subspace $\mathcal{R} = \mathcal{U} + \mathcal{B}$ satisfies $d_S(\mathcal{C}, \mathcal{R}) \le
   d + t$ with equality whenever $\mathcal{C} \cap \mathcal{B} = \{0\}$, and always admits a
   direct-sum decomposition $\mathcal{R} = \tilde{\mathcal{U}} \oplus \tilde{\mathcal{B}}$ with
   $\tilde{\mathcal{U}} = \mathcal{C} \cap \mathcal{R} \ge \mathcal{U}$ and
   $\mathcal{C} \cap \tilde{\mathcal{B}} = \{0\}$.

## Main declarations

* `scaledSubspace`, `scaledSubspaceEquiv`, `finrank_scaledSubspace`,
  `scaledSubspace_toSubmodule_self`, `scaledSubspace_mul_toSubmodule`,
  `scaledSubspace_le_scaledSubspace_toSubmodule`, `scaledSubspace_toSubmodule_eq_span`,
  `finrank_scaledSubspace_toSubmodule`: scaled subspaces $a\mathcal{W}$ and $a K$.
* `desarguesianSpread`, `scaledSubspace_toSubmodule_eq_iff`,
  `scaledSubspace_toSubmodule_eq_or_disjoint`, `disjoint_scaledSubspace_toSubmodule_iff`,
  `isPartialSpread_desarguesianSpread`, `isSpread_desarguesianSpread`,
  `isConstantDimCode_desarguesianSpread`, `isConstantDistCode_desarguesianSpread`,
  `isMinDistCode_desarguesianSpread`, `ncard_desarguesianSpread_mul_eq`,
  `ncard_desarguesianSpread`, `ncard_desarguesianSpread_eq_maxCodeCard`,
  `biUnion_inf_scaledSubspace_toSubmodule`,
  `disjoint_inf_scaledSubspace_toSubmodule_sdiff_zero`: Desarguesian spread code
  structure, intersection dichotomy, cardinality, optimality, and Appendix A partition.
* `IsNearestNeighbourDecoded`, `IsUniqueNearestNeighbourDecoded`,
  `exists_isNearestNeighbourDecoded`, `isUniqueNearestNeighbourDecoded_of_subspaceDist_lt`,
  `subspaceDist_sup_eq_of_even_of_disjoint`: nearest neighbour decoding, unique
  decoding below half minimum distance $k$, and non-uniqueness at distance $k = 2s$.
* `subspaceDist_sup_le_add`, `inf_sup_eq_left_of_disjoint`, `disjoint_of_le_of_disjoint`,
  `finrank_sup_eq_add_of_le_of_disjoint`, `subspaceDist_sup_eq_add_of_disjoint`,
  `exists_disjoint_sup_eq_of_le`: insertion–deletion error model distance bounds and
  canonical direct-sum decomposition $\mathcal{R} = \tilde{\mathcal{U}} \oplus \tilde{\mathcal{B}}$.

## Source correspondence

* `Preliminaries.tex`:
  * line 3: `scaledSubspace`, `scaledSubspaceEquiv`, `finrank_scaledSubspace`.
  * Definition 2 (`\label{def:spread_code}`, lines 21–30):
    `isPartialSpread_desarguesianSpread`, `isSpread_desarguesianSpread`,
    `isConstantDimCode_desarguesianSpread`, `isConstantDistCode_desarguesianSpread`,
    `isMinDistCode_desarguesianSpread`, `ncard_desarguesianSpread_mul_eq`,
    `ncard_desarguesianSpread`, `ncard_desarguesianSpread_eq_maxCodeCard`.
  * Definition 3 (`\label{def:subfield_spread}`, lines 34–43):
    `desarguesianSpread`, `scaledSubspace_toSubmodule_eq_iff`,
    `scaledSubspace_toSubmodule_eq_or_disjoint`, `disjoint_scaledSubspace_toSubmodule_iff`.
  * Definition 4 (`\label{def: Nearest neighbour decoder}`, lines 47–58):
    `IsNearestNeighbourDecoded`, `IsUniqueNearestNeighbourDecoded`,
    `exists_isNearestNeighbourDecoded`, `isUniqueNearestNeighbourDecoded_of_subspaceDist_lt`.
  * lines 61–64: `subspaceDist_sup_eq_of_even_of_disjoint`.
* `Decoding.tex`:
  * Subsection 3.1 (`\label{subsec: error model}`, lines 3–29):
    `subspaceDist_sup_le_add`, `inf_sup_eq_left_of_disjoint`, `disjoint_of_le_of_disjoint`,
    `finrank_sup_eq_add_of_le_of_disjoint`, `subspaceDist_sup_eq_add_of_disjoint`,
    `exists_disjoint_sup_eq_of_le`.
* `Appendix.tex`:
  * Subsection A.1 (`\label{app: visual expl}`, lines 8–12):
    `biUnion_inf_scaledSubspace_toSubmodule`, `disjoint_inf_scaledSubspace_toSubmodule_sdiff_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_16890

open SubspaceCode

/-! ### 1. Scaled subspaces $a\mathcal{W}$ -/

section ScaledSubspace

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

variable (F) in
/-- For an $F$-subspace $W \le E$ and an element $a \in E$, the scaled subspace
$a W = \{a w \mid w \in W\}$ is the image of $W$ under left multiplication by $a$. -/
def scaledSubspace (a : E) (W : Submodule F E) : Submodule F E :=
  W.map (LinearMap.mulLeft F a)

variable (F) in
/-- Definitional expansion of `scaledSubspace`. -/
lemma scaledSubspace_def (a : E) (W : Submodule F E) :
    scaledSubspace F a W = W.map (LinearMap.mulLeft F a) := by
  rfl

/-- Membership characterization for `scaledSubspace`: $x \in a W$ if and only if
$x = a w$ for some $w \in W$. -/
@[simp, grind =] lemma mem_scaledSubspace_iff {a : E} {W : Submodule F E} {x : E} :
    x ∈ scaledSubspace F a W ↔ ∃ w ∈ W, a * w = x :=
  Submodule.mem_map

/-- Scaling any subspace by $0$ yields the zero subspace $\bot$. -/
@[simp, grind =] lemma scaledSubspace_zero (W : Submodule F E) :
    scaledSubspace F (0 : E) W = ⊥ := by
  ext x
  simp only [mem_scaledSubspace_iff, zero_mul, Submodule.mem_bot]
  exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun hx ↦ ⟨0, W.zero_mem, hx.symm⟩⟩

/-- Scaling any subspace by $1$ leaves it unchanged. -/
@[simp, grind =] lemma scaledSubspace_one (W : Submodule F E) :
    scaledSubspace F (1 : E) W = W := by
  ext x
  simp

/-- Associativity of subspace scaling: $(a b) W = a (b W)$. -/
lemma scaledSubspace_mul (a b : E) (W : Submodule F E) :
    scaledSubspace F (a * b) W = scaledSubspace F a (scaledSubspace F b W) := by
  ext x
  simp only [mem_scaledSubspace_iff]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨b * w, ⟨w, hw, rfl⟩, (mul_assoc a b w).symm⟩
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨w, hw, mul_assoc a b w⟩

/-- Scaling the zero subspace $\bot$ by any $a \in E$ yields $\bot$. -/
@[simp, grind =] lemma scaledSubspace_bot (a : E) :
    scaledSubspace F a (⊥ : Submodule F E) = ⊥ :=
  Submodule.map_bot (LinearMap.mulLeft F a)

/-- Subspace scaling distributes over submodule sum ($\sqcup$). -/
lemma scaledSubspace_sup (a : E) (W₁ W₂ : Submodule F E) :
    scaledSubspace F a (W₁ ⊔ W₂) = scaledSubspace F a W₁ ⊔ scaledSubspace F a W₂ :=
  Submodule.map_sup W₁ W₂ (LinearMap.mulLeft F a)

/-- Subspace scaling by a nonzero element $a \neq 0$ distributes over submodule intersection
($\sqcap$). -/
lemma scaledSubspace_inf {a : E} (ha : a ≠ 0) (W₁ W₂ : Submodule F E) :
    scaledSubspace F a (W₁ ⊓ W₂) = scaledSubspace F a W₁ ⊓ scaledSubspace F a W₂ :=
  Submodule.map_inf (LinearMap.mulLeft F a) (mul_right_injective₀ ha)

/-- Subspace scaling is monotone with respect to submodule inclusion. -/
lemma scaledSubspace_mono (a : E) {W₁ W₂ : Submodule F E} (h : W₁ ≤ W₂) :
    scaledSubspace F a W₁ ≤ scaledSubspace F a W₂ :=
  Submodule.map_mono h

/-- For $a \neq 0$, membership $x \in a W$ is equivalent to $a⁻¹ x \in W$. -/
lemma mem_scaledSubspace_iff_inv_mul {a : E} (ha : a ≠ 0) {W : Submodule F E} {x : E} :
    x ∈ scaledSubspace F a W ↔ a⁻¹ * x ∈ W := by
  rw [mem_scaledSubspace_iff]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rwa [inv_mul_cancel_left₀ ha]
  · intro h
    exact ⟨a⁻¹ * x, h, mul_inv_cancel_left₀ ha x⟩

variable (F) in
/-- Left multiplication by a nonzero element $a \in E^\times$ induces an $F$-linear equivalence
$W \simeq_F a W$. -/
noncomputable def scaledSubspaceEquiv {a : E} (ha : a ≠ 0) (W : Submodule F E) :
    W ≃ₗ[F] scaledSubspace F a W where
  toFun w := ⟨a * (w : E), ⟨w, w.2, rfl⟩⟩
  invFun x := ⟨a⁻¹ * (x : E), (mem_scaledSubspace_iff_inv_mul ha).mp x.2⟩
  map_add' w₁ w₂ := by
    ext
    exact mul_add a (w₁ : E) (w₂ : E)
  map_smul' c w := by
    ext
    exact Algebra.mul_smul_comm c a (w : E)
  left_inv w := by
    ext
    exact inv_mul_cancel_left₀ ha (w : E)
  right_inv x := by
    ext
    exact mul_inv_cancel_left₀ ha (x : E)

/-- Coercion to $E$ of `scaledSubspaceEquiv` evaluates to left multiplication by $a$. -/
@[simp, grind =] lemma scaledSubspaceEquiv_apply {a : E} (ha : a ≠ 0) (W : Submodule F E) (w : W) :
    (scaledSubspaceEquiv F ha W w : E) = a * (w : E) := by
  rfl

/-- Coercion to $E$ of the inverse of `scaledSubspaceEquiv` evaluates to left multiplication by
$a⁻¹$. -/
@[simp, grind =] lemma scaledSubspaceEquiv_symm_apply {a : E} (ha : a ≠ 0) (W : Submodule F E)
    (x : scaledSubspace F a W) :
    ((scaledSubspaceEquiv F ha W).symm x : E) = a⁻¹ * (x : E) := by
  rfl

/-- Scaling an $F$-subspace $W \le E$ by a nonzero element $a \neq 0$ preserves its
$F$-dimension. -/
lemma finrank_scaledSubspace {a : E} (ha : a ≠ 0) (W : Submodule F E) :
    Module.finrank F (scaledSubspace F a W) = Module.finrank F W :=
  (scaledSubspaceEquiv F ha W).symm.finrank_eq

/-- For an intermediate field $K$ of $E / F$ and any nonzero $x \in K^\times$, scaling $K$ by $x$
stabilizes $K$: $x K = K$. -/
lemma scaledSubspace_toSubmodule_self {K : IntermediateField F E} {x : K} (hx : x ≠ 0) :
    scaledSubspace F (x : E) K.toSubmodule = K.toSubmodule := by
  have hxE : (x : E) ≠ 0 := by exact_mod_cast hx
  ext y
  rw [mem_scaledSubspace_iff_inv_mul hxE]
  change (x : E)⁻¹ * y ∈ K ↔ y ∈ K
  constructor
  · intro h
    have hmul : (x : E) * ((x : E)⁻¹ * y) ∈ K := K.mul_mem x.2 h
    rwa [mul_inv_cancel_left₀ hxE] at hmul
  · intro hy
    exact K.mul_mem (K.inv_mem x.2) hy

/-- For an intermediate field $K$ of $E / F$, any $a \in E$, and any nonzero $x \in K^\times$,
$(a x) K = a K$. -/
lemma scaledSubspace_mul_toSubmodule {K : IntermediateField F E} (a : E) {x : K} (hx : x ≠ 0) :
    scaledSubspace F (a * (x : E)) K.toSubmodule = scaledSubspace F a K.toSubmodule := by
  rw [scaledSubspace_mul, scaledSubspace_toSubmodule_self hx]

/-- If $U \le a K$ for an intermediate field $K$ of $E / F$ and $x \in K$, then $x U \le a K$. -/
lemma scaledSubspace_le_scaledSubspace_toSubmodule {K : IntermediateField F E} {a x : E}
    {U : Submodule F E} (hU : U ≤ scaledSubspace F a K.toSubmodule) (hx : x ∈ K) :
    scaledSubspace F x U ≤ scaledSubspace F a K.toSubmodule := by
  rintro _ ⟨u, hu, rfl⟩
  rcases mem_scaledSubspace_iff.mp (hU hu) with ⟨k, hk, rfl⟩
  refine mem_scaledSubspace_iff.mpr ⟨x * k, K.mul_mem hx hk, ?_⟩
  change a * (x * k) = x * (a * k)
  ring

/-- The scaled subfield subspace $a K$ coincides with the $K$-span of $\{a\}$ restricted to
$F$-scalars. -/
lemma scaledSubspace_toSubmodule_eq_span (K : IntermediateField F E) (a : E) :
    scaledSubspace F a K.toSubmodule = (Submodule.span K {a}).restrictScalars F := by
  ext x
  rw [mem_scaledSubspace_iff, Submodule.restrictScalars_mem, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨⟨w, hw⟩, ?_⟩
    change w * a = a * w
    exact mul_comm w a
  · rintro ⟨k, rfl⟩
    refine ⟨(k : E), k.2, ?_⟩
    change a * (k : E) = (k : E) * a
    exact mul_comm a (k : E)

/-- For $a \neq 0$, the $F$-dimension of $a K$ equals $\dim_F K$. -/
lemma finrank_scaledSubspace_toSubmodule {K : IntermediateField F E} {a : E} (ha : a ≠ 0) :
    Module.finrank F (scaledSubspace F a K.toSubmodule) = Module.finrank F K :=
  finrank_scaledSubspace ha K.toSubmodule

/-- Every element $a \in E$ belongs to the scaled subfield subspace $a K$. -/
lemma self_mem_scaledSubspace_toSubmodule (K : IntermediateField F E) (a : E) :
    a ∈ scaledSubspace F a K.toSubmodule :=
  mem_scaledSubspace_iff.mpr ⟨1, K.one_mem, mul_one a⟩

end ScaledSubspace

/-! ### 2. Desarguesian spread code -/

section DesarguesianSpread

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- **Desarguesian spread code** (Definition 3): for an intermediate
field $K$ of $E / F$, the Desarguesian spread code $\boldsymbol{\mathcal{D}}$ is the orbit of $K$
under the multiplicative action of $E^\times$:
$$\boldsymbol{\mathcal{D}} = \{a K \mid a \in E^\times\}.$$ -/
def desarguesianSpread (K : IntermediateField F E) : Set (Submodule F E) :=
  {W | ∃ a : E, a ≠ 0 ∧ W = scaledSubspace F a K.toSubmodule}

/-- Definitional expansion of `desarguesianSpread`. -/
lemma desarguesianSpread_def (K : IntermediateField F E) :
    desarguesianSpread K =
      {W | ∃ a : E, a ≠ 0 ∧ W = scaledSubspace F a K.toSubmodule} := by
  rfl

/-- Membership characterization for `desarguesianSpread`. -/
@[simp, grind =] lemma mem_desarguesianSpread_iff {K : IntermediateField F E}
    {W : Submodule F E} :
    W ∈ desarguesianSpread K ↔ ∃ a : E, a ≠ 0 ∧ W = scaledSubspace F a K.toSubmodule :=
  Iff.rfl

/-- For every nonzero $a \in E^\times$, the scaled subfield subspace $a K$ is a codeword of
`desarguesianSpread K`. -/
lemma scaledSubspace_toSubmodule_mem_desarguesianSpread (K : IntermediateField F E)
    {a : E} (ha : a ≠ 0) :
    scaledSubspace F a K.toSubmodule ∈ desarguesianSpread K :=
  ⟨a, ha, rfl⟩

/-- Two Desarguesian spread codewords $a K$ and $b K$ ($a, b \neq 0$) coincide if and only if
$b⁻¹ a \in K$. -/
lemma scaledSubspace_toSubmodule_eq_iff {K : IntermediateField F E} {a b : E}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    scaledSubspace F a K.toSubmodule = scaledSubspace F b K.toSubmodule ↔ b⁻¹ * a ∈ K := by
  constructor
  · intro h
    have ha_mem : a ∈ scaledSubspace F b K.toSubmodule :=
      h ▸ self_mem_scaledSubspace_toSubmodule K a
    exact (mem_scaledSubspace_iff_inv_mul hb).mp ha_mem
  · intro hmem
    have hne : (⟨b⁻¹ * a, hmem⟩ : K) ≠ 0 := by
      intro h0
      exact mul_ne_zero (inv_ne_zero hb) ha (congrArg Subtype.val h0)
    have hmul : b * (⟨b⁻¹ * a, hmem⟩ : K) = a := mul_inv_cancel_left₀ hb a
    rw [← hmul, scaledSubspace_mul_toSubmodule b hne]

/-- Two Desarguesian spread codewords $a K$ and $b K$ ($a, b \neq 0$) coincide if and only if
$a \in b K$. -/
lemma scaledSubspace_toSubmodule_eq_iff_mem {K : IntermediateField F E} {a b : E}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    scaledSubspace F a K.toSubmodule = scaledSubspace F b K.toSubmodule ↔
      a ∈ scaledSubspace F b K.toSubmodule :=
  (scaledSubspace_toSubmodule_eq_iff ha hb).trans
    (mem_scaledSubspace_iff_inv_mul (W := K.toSubmodule) hb).symm

/-- **Intersection dichotomy for Desarguesian spread codewords** (`Preliminaries.tex:42-43`):
for any $a, b \in E^\times$, the spaces $a K$ and $b K$ are either identical or disjoint
($a K \cap b K = \{0\}$). -/
theorem scaledSubspace_toSubmodule_eq_or_disjoint {K : IntermediateField F E} {a b : E}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    scaledSubspace F a K.toSubmodule = scaledSubspace F b K.toSubmodule ∨
      Disjoint (scaledSubspace F a K.toSubmodule) (scaledSubspace F b K.toSubmodule) := by
  by_cases h : scaledSubspace F a K.toSubmodule = scaledSubspace F b K.toSubmodule
  · exact Or.inl h
  · refine Or.inr (Submodule.disjoint_def.mpr fun c hca hcb ↦ ?_)
    by_contra hc0
    rcases mem_scaledSubspace_iff.mp hca with ⟨x₁, hx₁, rfl⟩
    rcases mem_scaledSubspace_iff.mp hcb with ⟨x₂, hx₂, hbx₂⟩
    have hx₁0 : x₁ ≠ 0 := right_ne_zero_of_mul hc0
    have ha_mem : a ∈ scaledSubspace F b K.toSubmodule := by
      refine mem_scaledSubspace_iff.mpr ⟨x₂ * x₁⁻¹, K.mul_mem hx₂ (K.inv_mem hx₁), ?_⟩
      rw [← mul_assoc, hbx₂, mul_inv_cancel_right₀ hx₁0]
    exact h ((scaledSubspace_toSubmodule_eq_iff_mem ha hb).mpr ha_mem)

/-- Two Desarguesian spread codewords $a K$ and $b K$ ($a, b \neq 0$) have trivial intersection if
and only if they are distinct subspaces. -/
theorem disjoint_scaledSubspace_toSubmodule_iff {K : IntermediateField F E} {a b : E}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    Disjoint (scaledSubspace F a K.toSubmodule) (scaledSubspace F b K.toSubmodule) ↔
      scaledSubspace F a K.toSubmodule ≠ scaledSubspace F b K.toSubmodule := by
  refine ⟨fun hdisj heq ↦ ?_, fun hne ↦
    (scaledSubspace_toSubmodule_eq_or_disjoint ha hb).resolve_left hne⟩
  rw [← heq, disjoint_self] at hdisj
  have ha_mem := self_mem_scaledSubspace_toSubmodule K a
  rw [hdisj, Submodule.mem_bot] at ha_mem
  exact ha ha_mem

/-- The Desarguesian spread code $\boldsymbol{\mathcal{D}}$ forms a partial spread of dimension
$k = \dim_F K$. -/
theorem isPartialSpread_desarguesianSpread (K : IntermediateField F E) :
    Projectivization.IsPartialSpread (Module.finrank F K) (desarguesianSpread K) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact finrank_scaledSubspace_toSubmodule ha
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
    exact (disjoint_scaledSubspace_toSubmodule_iff ha hb).mpr hne

/-- The Desarguesian spread code $\boldsymbol{\mathcal{D}}$ forms a projective spread of dimension
$k = \dim_F K$ covering all nonzero elements of $E$. -/
theorem isSpread_desarguesianSpread (K : IntermediateField F E) :
    Projectivization.IsSpread (Module.finrank F K) (desarguesianSpread K) :=
  ⟨isPartialSpread_desarguesianSpread K, fun v hv ↦
    ⟨scaledSubspace F v K.toSubmodule,
      scaledSubspace_toSubmodule_mem_desarguesianSpread K hv,
      self_mem_scaledSubspace_toSubmodule K v⟩⟩

/-- The Desarguesian spread code $\boldsymbol{\mathcal{D}}$ is a constant-dimension subspace code of
dimension $k = \dim_F K$. -/
theorem isConstantDimCode_desarguesianSpread (K : IntermediateField F E) :
    IsConstantDimCode (Module.finrank F K) (desarguesianSpread K) :=
  (isPartialSpread_desarguesianSpread K).1

/-- Over a finite-dimensional extension $E / F$, the Desarguesian spread code
$\boldsymbol{\mathcal{D}}$ is a constant-distance subspace code of distance $2 k = 2 \dim_F K$. -/
theorem isConstantDistCode_desarguesianSpread [FiniteDimensional F E]
    (K : IntermediateField F E) :
    IsConstantDistCode (2 * Module.finrank F K) (desarguesianSpread K) :=
  ((Projectivization.isPartialSpread_iff_isConstantDimCode_and_isConstantDistCode).mp
    (isPartialSpread_desarguesianSpread K)).2

/-- Over a finite-dimensional extension $E / F$, the Desarguesian spread code
$\boldsymbol{\mathcal{D}}$ has minimum subspace distance $2 k = 2 \dim_F K$. -/
theorem isMinDistCode_desarguesianSpread [FiniteDimensional F E] (K : IntermediateField F E) :
    IsMinDistCode (2 * Module.finrank F K) (desarguesianSpread K) :=
  IsMinDistCode.of_isConstantDistCode (isConstantDistCode_desarguesianSpread K)

/-- Over a finite base field $F$ and finite-dimensional extension $E / F$, the Desarguesian spread
code satisfies $|\boldsymbol{\mathcal{D}}| \cdot (q^k - 1) = q^n - 1$. -/
theorem ncard_desarguesianSpread_mul_eq [Finite F] [FiniteDimensional F E]
    (K : IntermediateField F E) :
    (desarguesianSpread K).ncard * (Nat.card F ^ Module.finrank F K - 1) =
      Nat.card F ^ Module.finrank F E - 1 := by
  have : Fintype F := Fintype.ofFinite F
  simpa only [Nat.card_eq_fintype_card] using
    (Projectivization.isSpread_iff_ncard_mul_eq (isPartialSpread_desarguesianSpread K)).mp
      (isSpread_desarguesianSpread K)

/-- Over a finite base field $F$ and finite-dimensional extension $E / F$, the cardinality of the
Desarguesian spread code is $|\boldsymbol{\mathcal{D}}| = (q^n - 1) / (q^k - 1)$. -/
theorem ncard_desarguesianSpread [Finite F] [FiniteDimensional F E] (K : IntermediateField F E) :
    (desarguesianSpread K).ncard =
      (Nat.card F ^ Module.finrank F E - 1) / (Nat.card F ^ Module.finrank F K - 1) := by
  have : FiniteDimensional F K :=
    Submodule.finiteDimensional_of_le (le_top : K.toSubmodule ≤ ⊤)
  have hmul := ncard_desarguesianSpread_mul_eq K
  have hq : 1 < Nat.card F := Finite.one_lt_card
  have hk : 0 < Module.finrank F K := Module.finrank_pos
  have hpos : 0 < Nat.card F ^ Module.finrank F K - 1 :=
    Nat.sub_pos_of_lt (one_lt_pow₀ hq hk.ne')
  rw [← hmul, Nat.mul_div_cancel _ hpos]

/-- Over a finite base field $F$ and finite-dimensional extension $E / F$, the Desarguesian spread
code achieves the maximum cardinality among constant-dimension $k = \dim_F K$ codes of minimum
subspace distance $2 k$ (`Preliminaries.tex:28`). -/
theorem ncard_desarguesianSpread_eq_maxCodeCard [Finite F] [FiniteDimensional F E]
    (K : IntermediateField F E) :
    (desarguesianSpread K).ncard =
      maxCodeCard F E (Module.finrank F K) (2 * Module.finrank F K) := by
  have : Fintype F := Fintype.ofFinite F
  have : FiniteDimensional F K :=
    Submodule.finiteDimensional_of_le (le_top : K.toSubmodule ≤ ⊤)
  refine le_antisymm
    ((isConstantDimCode_desarguesianSpread K).ncard_le_maxCodeCard
      (isMinDistCode_desarguesianSpread K)) ?_
  obtain ⟨C, hdim, hdist, hcard⟩ :=
    exists_isConstantDimCode_and_isMinDistCode_ncard_eq_maxCodeCard F E
      (Module.finrank F K) (2 * Module.finrank F K)
  have hps : Projectivization.IsPartialSpread (Module.finrank F K) C :=
    ⟨hdim, (isMinDistCode_two_mul_iff_pairwise_disjoint hdim).mp hdist⟩
  have hle := hps.ncard_mul_le
  have heq := ncard_desarguesianSpread_mul_eq K
  rw [Nat.card_eq_fintype_card] at heq
  have hpos : 0 < Fintype.card F ^ Module.finrank F K - 1 :=
    Nat.sub_pos_of_lt (one_lt_pow₀ Fintype.one_lt_card Module.finrank_pos.ne')
  rw [← hcard]
  exact Nat.le_of_mul_le_mul_right (hle.trans_eq heq.symm) hpos

/-- **Appendix A decomposition of a received subspace** (`\label{app: visual expl}`,
`Appendix.tex:8-12`): any subspace $\mathcal{R} \le E$ decomposes as the union of its intersections
with the Desarguesian spread codewords $b K$ over all $b \in E^\times$. -/
theorem biUnion_inf_scaledSubspace_toSubmodule (K : IntermediateField F E) (R : Submodule F E) :
    (R : Set E) = ⋃ (b : E) (_ : b ≠ 0), (R ⊓ scaledSubspace F b K.toSubmodule : Set E) := by
  ext x
  simp only [SetLike.mem_coe, Set.mem_iUnion]
  constructor
  · intro hx
    by_cases hx0 : x = 0
    · subst hx0
      exact ⟨1, one_ne_zero, ⟨R.zero_mem, (scaledSubspace F 1 K.toSubmodule).zero_mem⟩⟩
    · exact ⟨x, hx0, ⟨hx, self_mem_scaledSubspace_toSubmodule K x⟩⟩
  · rintro ⟨_, _, hxR, _⟩
    exact hxR

/-- Distinct Desarguesian spread slices $(\mathcal{R} \cap b_1 K) \setminus \{0\}$ and
$(\mathcal{R} \cap b_2 K) \setminus \{0\}$ of a received subspace $\mathcal{R}$ are disjoint
(`Appendix.tex:11`). -/
theorem disjoint_inf_scaledSubspace_toSubmodule_sdiff_zero {K : IntermediateField F E}
    (R : Submodule F E) {b₁ b₂ : E} (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0)
    (hne : scaledSubspace F b₁ K.toSubmodule ≠ scaledSubspace F b₂ K.toSubmodule) :
    Disjoint ((R ⊓ scaledSubspace F b₁ K.toSubmodule : Set E) \ {0})
      ((R ⊓ scaledSubspace F b₂ K.toSubmodule : Set E) \ {0}) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  have hdisj := (disjoint_scaledSubspace_toSubmodule_iff hb₁ hb₂).mpr hne
  have hx0 : x = 0 := Submodule.disjoint_def.mp hdisj x hx₁.1.2 hx₂.1.2
  exact hx₁.2 (Set.mem_singleton_iff.mpr hx0)

end DesarguesianSpread

/-! ### 3. Error model for subspace codes -/

section ErrorModel

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- **Insertion–deletion distance upper bound** (`Decoding.tex:20-21`): if a codeword $C$ has
dimension $k$, $U \le C$ is a $(k - d)$-dimensional subspace ($d$ deletions, $d \le k$), and $B$ is
a $t$-dimensional insertion subspace, then the received subspace $R = U \sqcup B$ satisfies
$d_S(C, U \sqcup B) \le d + t$. -/
theorem subspaceDist_sup_le_add [FiniteDimensional F E] {C U B : Submodule F E} {k d t : ℕ}
    (hC : Module.finrank F C = k) (hUC : U ≤ C) (hd : d ≤ k)
    (hU : Module.finrank F U = k - d) (hB : Module.finrank F B = t) :
    subspaceDist C (U ⊔ B) ≤ d + t := by
  rw [subspaceDist_eq_add_sub_two_mul, hC]
  have hsup : Module.finrank F ↥(U ⊔ B) ≤ (k - d) + t := by
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq U B
    omega
  have hinf : k - d ≤ Module.finrank F ↥(C ⊓ (U ⊔ B)) := by
    rw [← hU]
    exact Submodule.finrank_mono (le_inf hUC le_sup_left)
  omega

/-- If $U \le C$ and $C$ is disjoint from $B$, then $C \cap (U + B) = U$. -/
lemma inf_sup_eq_left_of_disjoint {C U B : Submodule F E} (hUC : U ≤ C)
    (hdisj : Disjoint C B) :
    C ⊓ (U ⊔ B) = U := by
  refine le_antisymm (fun x hx ↦ ?_) (le_inf hUC le_sup_left)
  rcases hx with ⟨hxC, hxUB⟩
  rcases Submodule.mem_sup.mp hxUB with ⟨u, hu, b, hb, rfl⟩
  have hbC : b ∈ C := by
    have : u + b - u ∈ C := C.sub_mem hxC (hUC hu)
    rwa [add_sub_cancel_left] at this
  have hb0 : b = 0 := Submodule.disjoint_def.mp hdisj b hbC hb
  rwa [hb0, add_zero]

/-- If $U \le C$ and $C$ is disjoint from $B$, then $U$ is disjoint from $B$. -/
lemma disjoint_of_le_of_disjoint {C U B : Submodule F E} (hUC : U ≤ C)
    (hdisj : Disjoint C B) :
    Disjoint U B :=
  hdisj.mono_left hUC

/-- If $U \le C$ and $C$ is disjoint from $B$, then $\dim_F(U + B) = \dim_F U + \dim_F B$. -/
lemma finrank_sup_eq_add_of_le_of_disjoint [FiniteDimensional F E] {C U B : Submodule F E}
    (hUC : U ≤ C) (hdisj : Disjoint C B) :
    Module.finrank F ↥(U ⊔ B) = Module.finrank F U + Module.finrank F B := by
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq U B
  have hbot : U ⊓ B = ⊥ := (disjoint_of_le_of_disjoint hUC hdisj).eq_bot
  rw [hbot, finrank_bot, add_zero] at hgrass
  exact hgrass

/-- **Exact insertion–deletion distance under disjoint insertions** (`Decoding.tex:22`): if
$\dim_F C = k$, $U \le C$ has dimension $k - d$ ($d \le k$), $\dim_F B = t$, and $C \cap B = \{0\}$,
then $d_S(C, U \sqcup B) = d + t$. -/
theorem subspaceDist_sup_eq_add_of_disjoint [FiniteDimensional F E] {C U B : Submodule F E}
    {k d t : ℕ} (hC : Module.finrank F C = k) (hUC : U ≤ C) (hdisj : Disjoint C B)
    (hd : d ≤ k) (hU : Module.finrank F U = k - d) (hB : Module.finrank F B = t) :
    subspaceDist C (U ⊔ B) = d + t := by
  rw [subspaceDist_eq_add_sub_two_mul, hC, finrank_sup_eq_add_of_le_of_disjoint hUC hdisj,
    inf_sup_eq_left_of_disjoint hUC hdisj, hU, hB]
  omega

/-- **Canonical direct-sum decomposition of a received subspace** (`Decoding.tex:23-29`): for any
$U \le C$ and insertion space $B$, setting $\tilde{U} = C \cap (U + B)$, we have $U \le \tilde{U}$
and there exists a complement $\tilde{B} \le U + B$ disjoint from $C$ (and from $\tilde{U}$) such
that $U + B = \tilde{U} \oplus \tilde{B}$. -/
theorem exists_disjoint_sup_eq_of_le {C U B : Submodule F E} (hUC : U ≤ C) :
    U ≤ C ⊓ (U ⊔ B) ∧
      ∃ B' ≤ U ⊔ B, Disjoint C B' ∧ Disjoint (C ⊓ (U ⊔ B)) B' ∧
        U ⊔ B = (C ⊓ (U ⊔ B)) ⊔ B' := by
  refine ⟨le_inf hUC le_sup_left, ?_⟩
  let R : Submodule F E := U ⊔ B
  let U' : Submodule F R := (C ⊓ R).comap R.subtype
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl U'
  let B' : Submodule F E := W.map R.subtype
  have hB'R : B' ≤ R := by
    rintro _ ⟨w, _, rfl⟩
    exact w.2
  have hdisjU' : Disjoint (C ⊓ R) B' := by
    rw [Submodule.disjoint_def]
    rintro _ hxU' ⟨w, hwW, rfl⟩
    have hwU' : w ∈ U' := hxU'
    have hw0 : w = 0 := Submodule.disjoint_def.mp hW.disjoint w hwU' hwW
    simp [hw0]
  have hdisjC : Disjoint C B' := by
    rw [Submodule.disjoint_def]
    intro x hxC hxB'
    exact Submodule.disjoint_def.mp hdisjU' x ⟨hxC, hB'R hxB'⟩ hxB'
  refine ⟨B', hB'R, hdisjC, hdisjU', le_antisymm ?_ (sup_le inf_le_right hB'R)⟩
  intro x hxR
  have hmem : (⟨x, hxR⟩ : R) ∈ U' ⊔ W := by
    rw [hW.sup_eq_top]
    exact Submodule.mem_top
  rcases Submodule.mem_sup.mp hmem with ⟨u, huU', w, hwW, huw⟩
  have hx_eq : x = (u : E) + (w : E) := by
    have := congrArg Subtype.val huw
    exact this.symm
  rw [hx_eq]
  exact Submodule.add_mem_sup huU' ⟨w, hwW, rfl⟩

end ErrorModel

/-! ### 4. Nearest Neighbour Decoder -/

section NearestNeighbourDecoder

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- **Nearest Neighbour Decoder (NND)** (`\label{def: Nearest neighbour decoder}`,
`Preliminaries.tex:47-55`): a codeword $\hat{\mathcal{C}} \in \boldsymbol{\mathcal{D}}$ is a nearest
neighbour decoding of a received subspace $\mathcal{R} \le E$ if it minimizes the subspace distance
$d_S(\mathcal{R}, \mathcal{C})$ among all codewords $\mathcal{C} \in \boldsymbol{\mathcal{D}}$. -/
def IsNearestNeighbourDecoded (K : IntermediateField F E) (R Chat : Submodule F E) : Prop :=
  Chat ∈ desarguesianSpread K ∧
    ∀ C ∈ desarguesianSpread K, subspaceDist R Chat ≤ subspaceDist R C

/-- Definitional expansion of `IsNearestNeighbourDecoded`. -/
lemma isNearestNeighbourDecoded_def (K : IntermediateField F E) (R Chat : Submodule F E) :
    IsNearestNeighbourDecoded K R Chat ↔
      Chat ∈ desarguesianSpread K ∧
        ∀ C ∈ desarguesianSpread K, subspaceDist R Chat ≤ subspaceDist R C :=
  Iff.rfl

/-- Unfolding equivalence for `IsNearestNeighbourDecoded`. -/
@[simp, grind =] lemma isNearestNeighbourDecoded_iff {K : IntermediateField F E}
    {R Chat : Submodule F E} :
    IsNearestNeighbourDecoded K R Chat ↔
      Chat ∈ desarguesianSpread K ∧
        ∀ C ∈ desarguesianSpread K, subspaceDist R Chat ≤ subspaceDist R C :=
  Iff.rfl

/-- **Unique Nearest Neighbour Decoding**: a codeword $\hat{\mathcal{C}} \in
\boldsymbol{\mathcal{D}}$ is the unique nearest neighbour decoding of $\mathcal{R}$ if every other
codeword $\mathcal{C} \in \boldsymbol{\mathcal{D}}$ with $\mathcal{C} \neq \hat{\mathcal{C}}$ has
strictly larger subspace distance $d_S(\mathcal{R}, \hat{\mathcal{C}}) < d_S(\mathcal{R},
\mathcal{C})$. -/
def IsUniqueNearestNeighbourDecoded (K : IntermediateField F E) (R Chat : Submodule F E) : Prop :=
  Chat ∈ desarguesianSpread K ∧
    ∀ C ∈ desarguesianSpread K, C ≠ Chat → subspaceDist R Chat < subspaceDist R C

/-- Definitional expansion of `IsUniqueNearestNeighbourDecoded`. -/
lemma isUniqueNearestNeighbourDecoded_def (K : IntermediateField F E) (R Chat : Submodule F E) :
    IsUniqueNearestNeighbourDecoded K R Chat ↔
      Chat ∈ desarguesianSpread K ∧
        ∀ C ∈ desarguesianSpread K, C ≠ Chat → subspaceDist R Chat < subspaceDist R C :=
  Iff.rfl

/-- Unfolding equivalence for `IsUniqueNearestNeighbourDecoded`. -/
@[simp, grind =] lemma isUniqueNearestNeighbourDecoded_iff {K : IntermediateField F E}
    {R Chat : Submodule F E} :
    IsUniqueNearestNeighbourDecoded K R Chat ↔
      Chat ∈ desarguesianSpread K ∧
        ∀ C ∈ desarguesianSpread K, C ≠ Chat → subspaceDist R Chat < subspaceDist R C :=
  Iff.rfl

/-- Every unique nearest neighbour decoded codeword is a nearest neighbour decoded codeword. -/
lemma IsUniqueNearestNeighbourDecoded.isNearestNeighbourDecoded {K : IntermediateField F E}
    {R Chat : Submodule F E} (h : IsUniqueNearestNeighbourDecoded K R Chat) :
    IsNearestNeighbourDecoded K R Chat :=
  ⟨h.1, fun C hC ↦ by
    by_cases hne : C = Chat
    · subst hne; exact le_rfl
    · exact (h.2 C hC hne).le⟩

/-- If $\hat{\mathcal{C}}$ is a unique nearest neighbour decoding of $\mathcal{R}$, then any nearest
neighbour decoding of $\mathcal{R}$ must equal $\hat{\mathcal{C}}$. -/
lemma IsUniqueNearestNeighbourDecoded.eq_of_isNearestNeighbourDecoded {K : IntermediateField F E}
    {R Chat C : Submodule F E} (huniq : IsUniqueNearestNeighbourDecoded K R Chat)
    (hC : IsNearestNeighbourDecoded K R C) :
    C = Chat := by
  by_contra hne
  exact (huniq.2 C hC.1 hne).not_ge (hC.2 Chat huniq.1)

/-- $\hat{\mathcal{C}}$ is the unique nearest neighbour decoding of $\mathcal{R}$ if and only if it
is a nearest neighbour decoding and every nearest neighbour decoding equals $\hat{\mathcal{C}}$. -/
theorem isUniqueNearestNeighbourDecoded_iff_forall_isNearestNeighbourDecoded
    {K : IntermediateField F E} {R Chat : Submodule F E} :
    IsUniqueNearestNeighbourDecoded K R Chat ↔
      IsNearestNeighbourDecoded K R Chat ∧
        ∀ C, IsNearestNeighbourDecoded K R C → C = Chat := by
  refine ⟨fun h ↦ ⟨h.isNearestNeighbourDecoded, fun _ hC ↦ h.eq_of_isNearestNeighbourDecoded hC⟩,
    ?_⟩
  rintro ⟨hChat, huniq⟩
  refine ⟨hChat.1, fun C hC hne ↦ lt_of_le_of_ne (hChat.2 C hC) fun heq ↦ hne ?_⟩
  exact huniq C ⟨hC, fun C' hC' ↦ heq ▸ hChat.2 C' hC'⟩

/-- Every received subspace $\mathcal{R} \le E$ admits at least one nearest neighbour decoded
codeword $\hat{\mathcal{C}} \in \boldsymbol{\mathcal{D}}$. -/
theorem exists_isNearestNeighbourDecoded (K : IntermediateField F E) (R : Submodule F E) :
    ∃ Chat, IsNearestNeighbourDecoded K R Chat := by
  let S : Set ℕ := {d | ∃ C ∈ desarguesianSpread K, subspaceDist R C = d}
  have hne : S.Nonempty :=
    ⟨subspaceDist R (scaledSubspace F 1 K.toSubmodule),
      scaledSubspace F 1 K.toSubmodule,
      scaledSubspace_toSubmodule_mem_desarguesianSpread K one_ne_zero, rfl⟩
  obtain ⟨Chat, hChat, hmin⟩ := Nat.sInf_mem hne
  refine ⟨Chat, hChat, fun C hC ↦ ?_⟩
  rw [hmin]
  exact Nat.sInf_le ⟨C, hC, rfl⟩

/-- **Unique decoding within half minimum distance** (`Preliminaries.tex:56-57`): if
$\mathcal{C}_0 \in \boldsymbol{\mathcal{D}}$ is the transmitted codeword and the received subspace
$\mathcal{R}$ satisfies $d_S(\mathcal{R}, \mathcal{C}_0) < k = \dim_F K$, then $\mathcal{C}_0$ is
the unique nearest neighbour decoding of $\mathcal{R}$. -/
theorem isUniqueNearestNeighbourDecoded_of_subspaceDist_lt [FiniteDimensional F E]
    {K : IntermediateField F E} {R C₀ : Submodule F E} (hC₀ : C₀ ∈ desarguesianSpread K)
    (hdist : subspaceDist R C₀ < Module.finrank F K) :
    IsUniqueNearestNeighbourDecoded K R C₀ := by
  refine ⟨hC₀, fun C hC hne ↦ ?_⟩
  have hcode : subspaceDist C₀ C = 2 * Module.finrank F K :=
    isConstantDistCode_desarguesianSpread K C₀ hC₀ C hC hne.symm
  have htri : subspaceDist C₀ C ≤ subspaceDist R C₀ + subspaceDist R C := by
    rw [subspaceDist_comm R C₀]
    exact subspaceDist_triangle C₀ R C
  omega

/-- **Non-uniqueness of nearest neighbour decoding at half minimum distance $k = 2s$**
(`Preliminaries.tex:61-64`): when $k = \dim_F K = 2s$ is even, $a K \neq b K$ are distinct
Desarguesian spread codewords, and the received subspace $\mathcal{R} = \mathcal{U}_a \sqcup
\mathcal{U}_b$ is formed by an $s$-dimensional subspace $\mathcal{U}_a \le a K$ ($s$ deletions) and
an $s$-dimensional subspace $\mathcal{U}_b \le b K$ ($s$ insertions from $b K$), $\mathcal{R}$ is at
distance $2s = k$ from both $a K$ and $b K$, so $a K$ is not the unique nearest neighbour decoding
of $\mathcal{R}$. -/
theorem subspaceDist_sup_eq_of_even_of_disjoint [FiniteDimensional F E]
    {K : IntermediateField F E} {s : ℕ} (hk : Module.finrank F K = 2 * s) {a b : E}
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hne : scaledSubspace F a K.toSubmodule ≠ scaledSubspace F b K.toSubmodule)
    {Ua Ub : Submodule F E} (hUa : Ua ≤ scaledSubspace F a K.toSubmodule)
    (hUb : Ub ≤ scaledSubspace F b K.toSubmodule)
    (hdimUa : Module.finrank F Ua = s) (hdimUb : Module.finrank F Ub = s) :
    subspaceDist (Ua ⊔ Ub) (scaledSubspace F a K.toSubmodule) = 2 * s ∧
      subspaceDist (Ua ⊔ Ub) (scaledSubspace F b K.toSubmodule) = 2 * s ∧
      ¬ IsUniqueNearestNeighbourDecoded K (Ua ⊔ Ub) (scaledSubspace F a K.toSubmodule) := by
  have hdisj : Disjoint (scaledSubspace F a K.toSubmodule) (scaledSubspace F b K.toSubmodule) :=
    (disjoint_scaledSubspace_toSubmodule_iff ha hb).mpr hne
  have hdimCa : Module.finrank F (scaledSubspace F a K.toSubmodule) = 2 * s :=
    (finrank_scaledSubspace_toSubmodule ha).trans hk
  have hdimCb : Module.finrank F (scaledSubspace F b K.toSubmodule) = 2 * s :=
    (finrank_scaledSubspace_toSubmodule hb).trans hk
  have hd_le : s ≤ 2 * s := by omega
  have hsub : 2 * s - s = s := by omega
  have hdist_a : subspaceDist (Ua ⊔ Ub) (scaledSubspace F a K.toSubmodule) = 2 * s := by
    rw [subspaceDist_comm]
    have h := subspaceDist_sup_eq_add_of_disjoint hdimCa hUa (hdisj.mono_right hUb)
      hd_le (hdimUa.trans hsub.symm) hdimUb
    omega
  have hdist_b : subspaceDist (Ua ⊔ Ub) (scaledSubspace F b K.toSubmodule) = 2 * s := by
    rw [subspaceDist_comm, sup_comm]
    have h := subspaceDist_sup_eq_add_of_disjoint hdimCb hUb (hdisj.symm.mono_right hUa)
      hd_le (hdimUb.trans hsub.symm) hdimUa
    omega
  refine ⟨hdist_a, hdist_b, fun huniq ↦ ?_⟩
  have hlt := huniq.2 (scaledSubspace F b K.toSubmodule)
    (scaledSubspace_toSubmodule_mem_desarguesianSpread K hb) hne.symm
  omega

end NearestNeighbourDecoder

end Papers.arxiv_2607_16890
