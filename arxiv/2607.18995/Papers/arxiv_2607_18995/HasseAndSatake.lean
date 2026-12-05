module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Klaus Regenauer-Lieb, Francois Nicot, Amir
   Saker, "Topological Foundations of Multi-Field Instabilities in Continua: Part 1: Foundations
   Part 2:Analytical Formulation for 1-D Spin Chains Part 3: Numerical Upscaling",
   arXiv:2607.18995 (v1), https://arxiv.org/abs/2607.18995. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_18995.Defs

/-!
# Hasse Lattice Hierarchy and Satake Contact-Network Correspondence

Combinatorial, order-theoretic, and algebraic foundations of the Hasse channel hierarchy
$\mathcal{H}_N$ and its structural duality with Satake's discrete contact-network complex for
`arXiv:2607.18995v1`:

1. **Hasse poset $\mathcal{H}_N$ of active channel subsets**: cardinality $2^N - 1$, level bounds
   $1 \le |\sigma| \le N$, binomial counts $\binom{N}{m}$, `hasseEdge` covering equivalence via
   `CovBy`, strict level monotonicity and acyclicity, subsystem dissipative positivity and
   conservative skew-symmetry under `subOp`, exhaustive Stable/Gateway parity partition, edge
   alternation, upward Gateway transit, Micro/Meso/Macro scale criteria, and the $N = 3$ hierarchy.
2. **Satake 2-complex and structural vanishing of $L_{VC}$**: finite cell complexes $(P, C, V)$ with
   discrete Poincaré identity $L_{vc} D_{cp} = 0$, non-degenerate 3-grain contacting triangle
   complex, contact-mediated skew operator $\mathcal{L}(S)$ on $(P \oplus C) \oplus V$, vanishing
   direct and two-step $P$--$V$ blocks, projection onto `vmcContactMatrix` with $L_{VC} = 0$, and
   parity-mandated determinant vanishing versus null-mode orientation under $L_{VC} \ne 0$.

## Main declarations

* `Papers.«arxiv-2607.18995».card_hasseNode`, `Papers.«arxiv-2607.18995».hasseNodesAtLevel`,
  `Papers.«arxiv-2607.18995».card_hasseNodesAtLevel`
* `Papers.«arxiv-2607.18995».hasseEdge_iff_covBy`,
  `Papers.«arxiv-2607.18995».not_transGen_hasseEdge_self`
* `Papers.«arxiv-2607.18995».posSemidef_symmBlock_subOp`,
  `Papers.«arxiv-2607.18995».posDef_symmBlock_subOp`,
  `Papers.«arxiv-2607.18995».isStableLayerLevel_hasseLevel_iff_not_isGatewayLayerLevel`,
  `Papers.«arxiv-2607.18995».exists_gateway_transit_of_level_two_mul`,
  `Papers.«arxiv-2607.18995».vmcApexNode`
* `Papers.«arxiv-2607.18995».SatakeCellComplex`, `Papers.«arxiv-2607.18995».triangleSatakeComplex`,
  `Papers.«arxiv-2607.18995».satakeCouplingOp`,
  `Papers.«arxiv-2607.18995».satakeChannelProject_eq_vmcContactMatrix`
* `Papers.«arxiv-2607.18995».det_vmcSkewFull`, `Papers.«arxiv-2607.18995».vmcFullNullVec`,
  `Papers.«arxiv-2607.18995».vmcSkewFull_mulVec_vmcFullNullVec`,
  `Papers.«arxiv-2607.18995».vmcFullNullVec_one_eq_zero_iff`

## Source correspondence

* `Paper1_Foundations.tex` (`arXiv:2607.18995v1`): `\label{sec:hasse}`, `\label{def:hasse}`,
  `\label{sec:satake}`, `\label{eq:satake_identity}`, `\label{prop:LVC_zero}`,
  `\label{fig:satake_vs_hasse}`, `\label{sec:hasse_parity}`, `\label{eq:alternating}`,
  `\label{fig:hasse_vmc}`, `\label{sec:cascade}`, `\label{def:scales}`, `\label{fig:cascade}`.
* `Paper1_Foundations_Supplement.tex` (`arXiv:2607.18995v1`): `\label{sec:LVC_proof}`.
-/

public section

namespace Papers.arxiv_2607_18995

open Matrix

/-! ### 1. Combinatorics, Covering Order, and Acyclicity of $\mathcal{H}_N$
(`\label{def:hasse}`, `\label{fig:satake_vs_hasse}`) -/

/-- The Hasse poset $\mathcal{H}_N$ of nonempty subsets of $\mathrm{Fin}\,N$ has cardinality
$2^N - 1$. -/
theorem card_hasseNode (N : ℕ) : Fintype.card (HasseNode N) = 2 ^ N - 1 := by
  rw [Fintype.card_subtype]
  have hfilter : (Finset.univ : Finset (Finset (Fin N))).filter Finset.Nonempty =
      (Finset.univ : Finset (Finset (Fin N))).erase ∅ := by
    ext s; simp [Finset.nonempty_iff_ne_empty]
  rw [hfilter, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_finset, Fintype.card_fin]

/-- Finite set of Hasse nodes $\sigma \in \mathcal{H}_N$ at a prescribed channel level $m$. -/
def hasseNodesAtLevel (N m : ℕ) : Finset (HasseNode N) :=
  Finset.univ.filter (fun σ ↦ hasseLevel σ = m)

theorem hasseNodesAtLevel_def (N m : ℕ) :
    hasseNodesAtLevel N m = Finset.univ.filter (fun σ ↦ hasseLevel σ = m) := by rfl

section HassePoset

variable {N : ℕ}

/-- Every node $\sigma \in \mathcal{H}_N$ has channel level at least $1$. -/
theorem one_le_hasseLevel (σ : HasseNode N) : 1 ≤ hasseLevel σ := by
  rw [hasseLevel_def]; exact σ.2.card_pos

/-- No node $\sigma \in \mathcal{H}_N$ has level $0$. -/
theorem hasseLevel_ne_zero (σ : HasseNode N) : hasseLevel σ ≠ 0 := by
  have h := one_le_hasseLevel σ; omega

/-- Every node $\sigma \in \mathcal{H}_N$ has channel level at most $N$. -/
theorem hasseLevel_le (σ : HasseNode N) : hasseLevel σ ≤ N := by
  rw [hasseLevel_def]; simpa using σ.1.card_le_univ

/-- For every integer $m$ with $1 \le m \le N$, $\mathcal{H}_N$ contains a node of level $m$. -/
theorem exists_hasseNode_of_level {m : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    ∃ σ : HasseNode N, hasseLevel σ = m := by
  have huniv : m ≤ (Finset.univ : Finset (Fin N)).card := by simpa using hmN
  obtain ⟨s, _, hscard⟩ := Finset.exists_subset_card_eq huniv
  exact ⟨⟨s, Finset.card_pos.mp (by omega)⟩, by rw [hasseLevel_mk, hscard]⟩

@[simp] theorem mem_hasseNodesAtLevel {m : ℕ} {σ : HasseNode N} :
    σ ∈ hasseNodesAtLevel N m ↔ hasseLevel σ = m := by simp [hasseNodesAtLevel]

/-- For every level $m \ge 1$, the number of nodes in $\mathcal{H}_N$ at level $m$ equals
$\binom{N}{m}$. -/
theorem card_hasseNodesAtLevel {m : ℕ} (hm : 1 ≤ m) :
    (hasseNodesAtLevel N m).card = N.choose m := by
  have himg : (hasseNodesAtLevel N m).image Subtype.val =
      (Finset.univ : Finset (Fin N)).powersetCard m := by
    ext s
    simp only [Finset.mem_image, mem_hasseNodesAtLevel, Finset.mem_powersetCard,
      Finset.subset_univ, true_and]
    refine ⟨?_, fun hcard ↦ ⟨⟨s, Finset.card_pos.mp (by omega)⟩,
      by rw [hasseLevel_mk, hcard], rfl⟩⟩
    rintro ⟨σ, rfl, rfl⟩; rw [hasseLevel_def]
  have hcard := congrArg Finset.card himg
  rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin] at hcard
  exact hcard

/-- Subtype-cardinality form of the binomial level count for $m \ge 1$. -/
theorem card_subtype_hasseLevel_eq {m : ℕ} (hm : 1 ≤ m) :
    Fintype.card {σ : HasseNode N // hasseLevel σ = m} = N.choose m := by
  rw [Fintype.card_subtype, ← hasseNodesAtLevel_def, card_hasseNodesAtLevel hm]

/-- Every Hasse edge raises the node level by exactly one: $|\tau| = |\sigma| + 1$. -/
theorem hasseLevel_eq_add_one_of_hasseEdge {σ τ : HasseNode N} (h : hasseEdge σ τ) :
    hasseLevel τ = hasseLevel σ + 1 := by
  rw [hasseLevel_def, hasseLevel_def]; exact (hasseEdge_iff.mp h).2

/-- A directed Hasse edge $\sigma \to \tau$ in $\mathcal{H}_N$ holds if and only if $\tau$ covers
$\sigma$ in the subset inclusion order (`σ ⋖ τ`). -/
theorem hasseEdge_iff_covBy {σ τ : HasseNode N} : hasseEdge σ τ ↔ σ ⋖ τ := by
  rw [hasseEdge_iff]
  constructor
  · rintro ⟨hssub, hcard⟩
    refine ⟨hssub, fun υ hσυ hυτ ↦ ?_⟩
    have h1 := Finset.card_lt_card hσυ; have h2 := Finset.card_lt_card hυτ; omega
  · intro hcov
    have hssub : σ.1 ⊂ τ.1 := hcov.lt
    refine ⟨hssub, ?_⟩
    obtain ⟨x, hxτ, hxσ⟩ := Finset.exists_of_ssubset hssub
    let υ : HasseNode N := ⟨insert x σ.1, Finset.insert_nonempty x σ.1⟩
    have hυτ : υ ≤ τ := Finset.insert_subset hxτ hssub.subset
    have hυ_eq : υ = τ := (lt_or_eq_of_le hυτ).resolve_left (hcov.2 (Finset.ssubset_insert hxσ))
    rw [← congrArg Subtype.val hυ_eq, Finset.card_insert_of_notMem hxσ]

/-- Along any nonempty directed path in $\mathcal{H}_N$, the channel level strictly increases. -/
theorem hasseLevel_lt_of_transGen_hasseEdge {σ τ : HasseNode N}
    (h : Relation.TransGen hasseEdge σ τ) : hasseLevel σ < hasseLevel τ := by
  induction h with
  | single he => have hstep := hasseLevel_eq_add_one_of_hasseEdge he; omega
  | tail _ he ih => have hstep := hasseLevel_eq_add_one_of_hasseEdge he; omega

/-- Irreflexivity of Hasse covering edges: no node has a self-edge. -/
theorem not_hasseEdge_self (σ : HasseNode N) : ¬ hasseEdge σ σ :=
  fun h ↦ Nat.lt_irrefl _ (hasseLevel_lt_of_transGen_hasseEdge (Relation.TransGen.single h))

/-- Acyclicity of $\mathcal{H}_N$: no nonempty directed path of Hasse edges returns to its start. -/
theorem not_transGen_hasseEdge_self (σ : HasseNode N) : ¬ Relation.TransGen hasseEdge σ σ :=
  fun h ↦ Nat.lt_irrefl _ (hasseLevel_lt_of_transGen_hasseEdge h)

/-! ### 2. Subsystem Symmetry, Parity Alternation, and Scale Hierarchy
(`\label{eq:alternating}`, `\label{def:scales}`, `\label{sec:cascade}`) -/

/-- Principal restriction to $\sigma \in \mathcal{H}_N$ preserves positive semidefiniteness of the
symmetric dissipative block $\mathsf{D}$. -/
theorem posSemidef_symmBlock_subOp {A : Matrix (Fin N) (Fin N) ℝ}
    (hD : (symmBlock A).PosSemidef) (σ : HasseNode N) : (symmBlock (subOp A σ)).PosSemidef := by
  rw [symmBlock_subOp, subOp_def]; exact hD.submatrix Subtype.val

/-- Principal restriction to $\sigma \in \mathcal{H}_N$ preserves strict positive definiteness of
the symmetric dissipative block $\mathsf{D}$. -/
theorem posDef_symmBlock_subOp {A : Matrix (Fin N) (Fin N) ℝ}
    (hD : (symmBlock A).PosDef) (σ : HasseNode N) : (symmBlock (subOp A σ)).PosDef := by
  rw [symmBlock_subOp, subOp_def]; exact hD.submatrix Subtype.val_injective

/-- Principal restriction to $\sigma \in \mathcal{H}_N$ preserves skew-symmetry of the conservative
block $\mathsf{L}$. -/
@[simp] theorem transpose_subOp_skewBlock (A : Matrix (Fin N) (Fin N) ℝ) (σ : HasseNode N) :
    (subOp (skewBlock A) σ)ᵀ = -subOp (skewBlock A) σ := by
  rw [← skewBlock_subOp, transpose_skewBlock]

/-- Exhaustive disjoint parity partition of $\mathcal{H}_N$: every node $\sigma \in \mathcal{H}_N$
lies in a Stable Layer (even cardinality $\ge 2$) if and only if it does not lie in a Gateway Layer
(odd cardinality). -/
theorem isStableLayerLevel_hasseLevel_iff_not_isGatewayLayerLevel (σ : HasseNode N) :
    IsStableLayerLevel (hasseLevel σ) ↔ ¬ IsGatewayLayerLevel (hasseLevel σ) := by
  rw [isStableLayerLevel_iff, isGatewayLayerLevel_iff, Nat.not_odd_iff_even]
  exact and_iff_right (hasseLevel_ne_zero σ)

/-- Dual form of the Hasse parity partition: $\sigma \in \mathcal{H}_N$ lies in a Gateway Layer if
and only if it does not lie in a Stable Layer. -/
theorem isGatewayLayerLevel_hasseLevel_iff_not_isStableLayerLevel (σ : HasseNode N) :
    IsGatewayLayerLevel (hasseLevel σ) ↔ ¬ IsStableLayerLevel (hasseLevel σ) := by
  rw [isStableLayerLevel_hasseLevel_iff_not_isGatewayLayerLevel, not_not]

/-- Every Stable Layer node in $\mathcal{H}_N$ has channel cardinality at least $2$. -/
theorem two_le_hasseLevel_of_isStableLayerLevel {σ : HasseNode N}
    (h : IsStableLayerLevel (hasseLevel σ)) : 2 ≤ hasseLevel σ := by
  obtain ⟨hne, k, hk⟩ := isStableLayerLevel_iff.mp h; omega

/-- Along any Hasse covering edge $\sigma \to \tau$, $\sigma$ is a Gateway node if and only if
$\tau$ is a Stable node. -/
theorem isGatewayLayerLevel_iff_isStableLayerLevel_of_hasseEdge {σ τ : HasseNode N}
    (h : hasseEdge σ τ) :
    IsGatewayLayerLevel (hasseLevel σ) ↔ IsStableLayerLevel (hasseLevel τ) := by
  have hstep := hasseLevel_eq_add_one_of_hasseEdge h
  rw [isGatewayLayerLevel_iff, isStableLayerLevel_iff, hstep]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨by omega, k + 1, by omega⟩, fun ⟨_, k, hk⟩ ↦ ⟨k - 1, by omega⟩⟩

/-- Strict parity alternation along every Hasse covering edge $\sigma \to \tau$: either $\sigma$ is
Stable and $\tau$ is Gateway, or $\sigma$ is Gateway and $\tau$ is Stable. -/
theorem stable_and_gateway_or_gateway_and_stable_of_hasseEdge {σ τ : HasseNode N}
    (h : hasseEdge σ τ) :
    (IsStableLayerLevel (hasseLevel σ) ∧ IsGatewayLayerLevel (hasseLevel τ)) ∨
      (IsGatewayLayerLevel (hasseLevel σ) ∧ IsStableLayerLevel (hasseLevel τ)) := by
  by_cases hG : IsGatewayLayerLevel (hasseLevel σ)
  · exact Or.inr ⟨hG, (isGatewayLayerLevel_iff_isStableLayerLevel_of_hasseEdge h).mp hG⟩
  · have hS := (isStableLayerLevel_hasseLevel_iff_not_isGatewayLayerLevel σ).mpr hG
    have hnotSτ : ¬ IsStableLayerLevel (hasseLevel τ) := fun hSτ ↦
      hG ((isGatewayLayerLevel_iff_isStableLayerLevel_of_hasseEdge h).mpr hSτ)
    exact Or.inl ⟨hS, (isGatewayLayerLevel_hasseLevel_iff_not_isStableLayerLevel τ).mpr hnotSτ⟩

/-- Discrete intermediate-level property of Hasse paths: any directed path from $\sigma$ to $\tau$
visits an intermediate node at every integer level strictly between $|\sigma|$ and $|\tau|$. -/
theorem exists_intermediate_of_transGen_hasseEdge {m : ℕ} {σ τ : HasseNode N}
    (hpath : Relation.TransGen hasseEdge σ τ)
    (hlow : hasseLevel σ < m) (hhigh : m < hasseLevel τ) :
    ∃ υ : HasseNode N,
      Relation.TransGen hasseEdge σ υ ∧ Relation.TransGen hasseEdge υ τ ∧ hasseLevel υ = m := by
  induction hpath with
  | single he => have hstep := hasseLevel_eq_add_one_of_hasseEdge he; omega
  | @tail π ρ hσπ hπρ ih =>
    have hstep := hasseLevel_eq_add_one_of_hasseEdge hπρ
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (hstep ▸ hhigh)) with hlt | rfl
    · obtain ⟨υ, hσυ, hυπ, hlvl⟩ := ih hlt
      exact ⟨υ, hσυ, Relation.TransGen.tail hυπ hπρ, hlvl⟩
    · exact ⟨π, hσπ, Relation.TransGen.single hπρ, rfl⟩

/-- Mandatory Gateway transit for upward routing across levels: any directed `hasseEdge`-path from
a Stable node $\sigma$ at even level $2k$ to a node $\tau$ at level $\ge 2k + 2$ must pass through
an intermediate Gateway node at odd level $2k + 1$. -/
theorem exists_gateway_transit_of_level_two_mul {k : ℕ} {σ τ : HasseNode N}
    (hσ : hasseLevel σ = 2 * k) (hτ : 2 * k + 2 ≤ hasseLevel τ)
    (hpath : Relation.TransGen hasseEdge σ τ) :
    ∃ υ : HasseNode N,
      Relation.TransGen hasseEdge σ υ ∧ Relation.TransGen hasseEdge υ τ ∧
      hasseLevel υ = 2 * k + 1 ∧ IsGatewayLayerLevel (hasseLevel υ) := by
  obtain ⟨υ, hσυ, hυτ, hlvl⟩ :=
    exists_intermediate_of_transGen_hasseEdge (m := 2 * k + 1) hpath (by omega) (by omega)
  exact ⟨υ, hσυ, hυτ, hlvl, by rw [hlvl, isGatewayLayerLevel_iff]; exact ⟨k, rfl⟩⟩

/-- Micro-scale characterization: `hasseScaleOf σ = .microScale` iff $|\sigma| \in \{1, 2\}$. -/
@[simp] theorem hasseScaleOf_eq_microScale_iff (σ : HasseNode N) :
    hasseScaleOf σ = HasseScale.microScale ↔ hasseLevel σ = 1 ∨ hasseLevel σ = 2 := by
  have h1 := one_le_hasseLevel σ
  rw [hasseScaleOf_def]; split_ifs with hle2 hle4 <;> simp only [true_iff, false_iff] <;> omega

/-- Meso-scale characterization: `hasseScaleOf σ = .mesoScale` iff $|\sigma| \in \{3, 4\}$. -/
@[simp] theorem hasseScaleOf_eq_mesoScale_iff (σ : HasseNode N) :
    hasseScaleOf σ = HasseScale.mesoScale ↔ hasseLevel σ = 3 ∨ hasseLevel σ = 4 := by
  rw [hasseScaleOf_def]; split_ifs with hle2 hle4 <;> simp only [true_iff, false_iff] <;> omega

/-- Macro-scale characterization: `hasseScaleOf σ = .macroScale` iff $|\sigma| \ge 5$. -/
@[simp] theorem hasseScaleOf_eq_macroScale_iff (σ : HasseNode N) :
    hasseScaleOf σ = HasseScale.macroScale ↔ 5 ≤ hasseLevel σ := by
  rw [hasseScaleOf_def]; split_ifs with hle2 hle4 <;> simp only [true_iff, false_iff] <;> omega

end HassePoset

/-! ### 3. Concrete $N = 3$ VMC Hasse Hierarchy (`\label{fig:hasse_vmc}`) -/

/-- Full three-channel VMC apex node $\{0, 1, 2\} \in \mathcal{H}_3$. -/
def vmcApexNode : HasseNode 3 := ⟨Finset.univ, Finset.univ_nonempty⟩

theorem vmcApexNode_def : vmcApexNode = ⟨Finset.univ, Finset.univ_nonempty⟩ := by rfl

@[simp] theorem vmcApexNode_val : vmcApexNode.1 = Finset.univ := by rfl

@[simp] theorem hasseLevel_vmcApexNode : hasseLevel vmcApexNode = 3 := by
  rw [vmcApexNode_def, hasseLevel_mk, Finset.card_univ, Fintype.card_fin]

/-- The VMC Hasse diagram $\mathcal{H}_3$ contains $7$ nodes in total, decomposed into $3$
level-$1$ singletons, $3$ level-$2$ pairs, and $1$ level-$3$ apex. -/
theorem card_hasseNode_three :
    Fintype.card (HasseNode 3) = 7 ∧ (hasseNodesAtLevel 3 1).card = 3 ∧
      (hasseNodesAtLevel 3 2).card = 3 ∧ (hasseNodesAtLevel 3 3).card = 1 :=
  ⟨by rw [card_hasseNode]; norm_num, by rw [card_hasseNodesAtLevel (by omega)]; norm_num,
    by rw [card_hasseNodesAtLevel (by omega)]; norm_num,
    by rw [card_hasseNodesAtLevel (by omega)]; norm_num⟩

/-- The unique level-$3$ node of $\mathcal{H}_3$ is `vmcApexNode`, which is a Meso-scale Gateway
Layer, while every level-$2$ node of $\mathcal{H}_3$ is a Micro-scale Stable Layer. -/
theorem hasseNodesAtLevel_three_apex_and_pairs :
    hasseNodesAtLevel 3 3 = {vmcApexNode} ∧ IsGatewayLayerLevel (hasseLevel vmcApexNode) ∧
      hasseScaleOf vmcApexNode = HasseScale.mesoScale ∧
      ∀ σ ∈ hasseNodesAtLevel 3 2,
        IsStableLayerLevel (hasseLevel σ) ∧ hasseScaleOf σ = HasseScale.microScale := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext σ; simp only [mem_hasseNodesAtLevel, Finset.mem_singleton]
    refine ⟨fun hcard ↦ Subtype.ext (Finset.eq_univ_of_card σ.1 ?_),
      fun h ↦ h ▸ hasseLevel_vmcApexNode⟩
    rwa [← hasseLevel_def]
  · rw [hasseLevel_vmcApexNode, isGatewayLayerLevel_iff]; exact ⟨1, rfl⟩
  · rw [hasseScaleOf_eq_mesoScale_iff, hasseLevel_vmcApexNode]; exact Or.inl rfl
  · intro σ hσ
    have hcard : hasseLevel σ = 2 := mem_hasseNodesAtLevel.mp hσ
    exact ⟨by rw [hcard, isStableLayerLevel_iff]; exact ⟨by omega, 1, rfl⟩,
      by rw [hasseScaleOf_eq_microScale_iff, hcard]; exact Or.inr rfl⟩

/-! ### 4. Satake 2-Complex and Structural Vanishing of $L_{VC}$
(`\label{eq:satake_identity}`, `\label{prop:LVC_zero}`, `\label{sec:LVC_proof}`) -/

/-- Finite Satake spatial contact-network 2-complex on particle centres $P$, contact points $C$,
and void centres $V$, equipped with particle-contact incidence matrix
$D_{cp} : \mathrm{Matrix}\,C\,P\,\mathbb{R}$ and contact-void loop matrix
$L_{vc} : \mathrm{Matrix}\,V\,C\,\mathbb{R}$ satisfying the discrete Poincaré identity
$L_{vc} D_{cp} = 0$. -/
@[ext]
structure SatakeCellComplex (P C V : Type*) [Fintype P] [Fintype C] [Fintype V] where
  /-- Oriented particle-to-contact incidence matrix $D_{cp}$. -/
  incidence : Matrix C P ℝ
  /-- Oriented contact-to-void loop matrix $L_{vc}$. -/
  loop : Matrix V C ℝ
  /-- Discrete Poincaré lemma: sequential composition of incidence and loop vanishes. -/
  loop_mul_incidence : loop * incidence = 0

attribute [simp] SatakeCellComplex.loop_mul_incidence

/-- Discrete Poincaré identity $L_{vc} D_{cp} = 0$ for the 3-grain contacting triangle with
cycle loop $\begin{pmatrix} 1 & 1 & 1 \end{pmatrix}$ around the central void. -/
theorem triangleLoop_mul_triangleIncidence :
    Matrix.of ![![(1 : ℝ), 1, 1]] *
      Matrix.of ![![(-1 : ℝ), 1, 0], ![0, -1, 1], ![1, 0, -1]] = 0 := by
  ext i j; fin_cases i; fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- Concrete non-degenerate Satake 2-complex of three contacting grains around a central void. -/
def triangleSatakeComplex : SatakeCellComplex (Fin 3) (Fin 3) (Fin 1) where
  incidence := Matrix.of ![![-1, 1, 0], ![0, -1, 1], ![1, 0, -1]]
  loop := Matrix.of ![![1, 1, 1]]
  loop_mul_incidence := triangleLoop_mul_triangleIncidence

theorem triangleSatakeComplex_def :
    triangleSatakeComplex =
      ⟨Matrix.of ![![-1, 1, 0], ![0, -1, 1], ![1, 0, -1]],
        Matrix.of ![![1, 1, 1]], triangleLoop_mul_triangleIncidence⟩ := by rfl

@[simp] theorem triangleSatakeComplex_incidence_apply (i j : Fin 3) :
    triangleSatakeComplex.incidence i j =
      (![![-1, 1, 0], ![0, -1, 1], ![1, 0, -1]] : Fin 3 → Fin 3 → ℝ) i j := by rfl

@[simp] theorem triangleSatakeComplex_loop_apply (i : Fin 1) (j : Fin 3) :
    triangleSatakeComplex.loop i j = (![![1, 1, 1]] : Fin 1 → Fin 3 → ℝ) i j := by rfl

/-- Both the incidence operator $D_{cp}$ and loop operator $L_{vc}$ of `triangleSatakeComplex`
are non-zero. -/
theorem triangleSatakeComplex_nondegenerate :
    triangleSatakeComplex.incidence ≠ 0 ∧ triangleSatakeComplex.loop ≠ 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h01 : triangleSatakeComplex.incidence 0 1 = 0 := by rw [h]; rfl
    norm_num at h01
  · have h00 : triangleSatakeComplex.loop 0 0 = 0 := by rw [h]; rfl
    norm_num at h00

section SatakeBasis

variable {P C V : Type*}

/-- Synthesis matrix embedding three channel mode profiles `uP : P → ℝ` ($V$), `uC : C → ℝ` ($M$),
and `uV : V → ℝ` ($C$) into the full entity space `(P ⊕ C) ⊕ V`. -/
def satakeChannelBasis (uP : P → ℝ) (uC : C → ℝ) (uV : V → ℝ) :
    Matrix ((P ⊕ C) ⊕ V) (Fin 3) ℝ :=
  Matrix.of fun x ↦ ![Matrix.vec3 uP 0 0 x, Matrix.vec3 0 uC 0 x, Matrix.vec3 0 0 uV x]

theorem satakeChannelBasis_def (uP : P → ℝ) (uC : C → ℝ) (uV : V → ℝ) :
    satakeChannelBasis uP uC uV =
      Matrix.of fun x ↦ ![Matrix.vec3 uP 0 0 x, Matrix.vec3 0 uC 0 x, Matrix.vec3 0 0 uV x] := by
  rfl

@[simp] theorem satakeChannelBasis_col_zero (uP : P → ℝ) (uC : C → ℝ) (uV : V → ℝ)
    (x : (P ⊕ C) ⊕ V) : satakeChannelBasis uP uC uV x 0 = Matrix.vec3 uP 0 0 x := by rfl

@[simp] theorem satakeChannelBasis_col_one (uP : P → ℝ) (uC : C → ℝ) (uV : V → ℝ)
    (x : (P ⊕ C) ⊕ V) : satakeChannelBasis uP uC uV x 1 = Matrix.vec3 0 uC 0 x := by rfl

@[simp] theorem satakeChannelBasis_col_two (uP : P → ℝ) (uC : C → ℝ) (uV : V → ℝ)
    (x : (P ⊕ C) ⊕ V) : satakeChannelBasis uP uC uV x 2 = Matrix.vec3 0 0 uV x := by rfl

end SatakeBasis

section SatakeOperator

variable {P C V : Type*} [Fintype P] [Fintype C] [Fintype V]

/-- Transpose form of the discrete Poincaré identity: $D_{cp}^T L_{vc}^T = 0$. -/
@[simp] theorem SatakeCellComplex.incidence_transpose_mul_loop_transpose
    (S : SatakeCellComplex P C V) : S.incidenceᵀ * S.loopᵀ = 0 := by
  rw [← transpose_mul, S.loop_mul_incidence, transpose_zero]

/-- Contact-mediated skew-symmetric coupling operator $\mathcal{L}(S)$ on $(P \oplus C) \oplus V$
induced by a Satake cell complex $S$, with particle-contact coupling $D_{cp}$, contact-void
coupling $L_{vc}$, and zero direct particle-void block. -/
def satakeCouplingOp (S : SatakeCellComplex P C V) : Matrix ((P ⊕ C) ⊕ V) ((P ⊕ C) ⊕ V) ℝ :=
  Matrix.fromBlocks3 0 S.incidenceᵀ 0 (-S.incidence) 0 S.loopᵀ 0 (-S.loop) 0

theorem satakeCouplingOp_def (S : SatakeCellComplex P C V) :
    satakeCouplingOp S =
      Matrix.fromBlocks3 0 S.incidenceᵀ 0 (-S.incidence) 0 S.loopᵀ 0 (-S.loop) 0 := by rfl

/-- Direct particle-to-void $(P, V)$ entries of $\mathcal{L}(S)$ vanish identically. -/
@[simp] theorem satakeCouplingOp_apply_pv (S : SatakeCellComplex P C V) (p : P) (v : V) :
    satakeCouplingOp S (Sum.inl (Sum.inl p)) (Sum.inr v) = 0 := by simp [satakeCouplingOp]

/-- Direct void-to-particle $(V, P)$ entries of $\mathcal{L}(S)$ vanish identically. -/
@[simp] theorem satakeCouplingOp_apply_vp (S : SatakeCellComplex P C V) (v : V) (p : P) :
    satakeCouplingOp S (Sum.inr v) (Sum.inl (Sum.inl p)) = 0 := by simp [satakeCouplingOp]

/-- Action of $\mathcal{L}(S)$ on a partitioned state vector `(uP, uC, uV)`. -/
@[simp] theorem satakeCouplingOp_mulVec_vec3 (S : SatakeCellComplex P C V)
    (uP : P → ℝ) (uC : C → ℝ) (uV : V → ℝ) :
    satakeCouplingOp S *ᵥ Matrix.vec3 uP uC uV =
      Matrix.vec3 (S.incidenceᵀ *ᵥ uC) (-(S.incidence *ᵥ uP) + S.loopᵀ *ᵥ uV)
        (-(S.loop *ᵥ uC)) := by
  rw [satakeCouplingOp_def, Matrix.fromBlocks3_mulVec_vec3]; simp [neg_mulVec]

/-- The Satake contact-mediated coupling operator $\mathcal{L}(S)$ is skew-symmetric:
$(\mathcal{L}(S))^T = -\mathcal{L}(S)$. -/
@[simp] theorem transpose_satakeCouplingOp (S : SatakeCellComplex P C V) :
    (satakeCouplingOp S)ᵀ = -satakeCouplingOp S := by
  rw [satakeCouplingOp_def, Matrix.fromBlocks3_transpose, Matrix.fromBlocks3_neg,
    Matrix.fromBlocks3_ext_iff]
  simp

/-- Two-step operator composition $\mathcal{L}(S) \mathcal{L}(S)$: by the discrete Poincaré
identity $L_{vc} D_{cp} = 0$, all off-diagonal blocks—including the sequential $P \to C \to V$
and $V \to C \to P$ two-step blocks—vanish identically, leaving a pure block-diagonal matrix. -/
theorem satakeCouplingOp_mul_self (S : SatakeCellComplex P C V) :
    satakeCouplingOp S * satakeCouplingOp S =
      Matrix.fromBlocks3
        (-(S.incidenceᵀ * S.incidence)) 0 0
        0 (-(S.incidence * S.incidenceᵀ) - S.loopᵀ * S.loop) 0
        0 0 (-(S.loop * S.loopᵀ)) := by
  rw [satakeCouplingOp_def, Matrix.fromBlocks3_mul, Matrix.fromBlocks3_ext_iff]
  refine ⟨by simp, by simp, ?_, by simp, ?_, by simp, ?_, by simp, by simp⟩
  · simp [S.incidence_transpose_mul_loop_transpose]
  · simp [sub_eq_add_neg]
  · simp [S.loop_mul_incidence]

/-- Explicit vanishing of the $(P, V)$ and $(V, P)$ blocks of $(\mathcal{L}(S))^2$ via the
discrete Poincaré identity $L_{vc} D_{cp} = 0$. -/
theorem satakeCouplingOp_sq_apply_pv_vp [DecidableEq P] [DecidableEq C] [DecidableEq V]
    (S : SatakeCellComplex P C V) (p : P) (v : V) :
    (satakeCouplingOp S ^ 2) (Sum.inl (Sum.inl p)) (Sum.inr v) = 0 ∧
      (satakeCouplingOp S ^ 2) (Sum.inr v) (Sum.inl (Sum.inl p)) = 0 := by
  rw [sq, satakeCouplingOp_mul_self]; simp

/-- Structural vanishing of $L_{VC}$ under the Satake--VMC channel correspondence: projecting
$\mathcal{L}(S)$ onto any triple of channel mode vectors `(uP, uC, uV)` produces
`vmcContactMatrix lVM lMC` (`vmcSkewFull lVM lMC 0`) with $L_{VC} = 0$, where
$l_{VM} = \langle u_P, D_{cp}^T u_C \rangle$ and $l_{MC} = \langle u_C, L_{vc}^T u_V \rangle$. -/
theorem satakeChannelProject_eq_vmcContactMatrix (S : SatakeCellComplex P C V)
    (uP : P → ℝ) (uC : C → ℝ) (uV : V → ℝ) :
    (satakeChannelBasis uP uC uV)ᵀ * satakeCouplingOp S * satakeChannelBasis uP uC uV =
      vmcContactMatrix (uP ⬝ᵥ (S.incidenceᵀ *ᵥ uC)) (uC ⬝ᵥ (S.loopᵀ *ᵥ uV)) := by
  have hcol : ∀ j : Fin 3,
      (satakeCouplingOp S * satakeChannelBasis uP uC uV)ᵀ j =
        satakeCouplingOp S *ᵥ (satakeChannelBasis uP uC uV)ᵀ j := fun j ↦ by
    ext x; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hentry : ∀ i j : Fin 3,
      ((satakeChannelBasis uP uC uV)ᵀ * satakeCouplingOp S * satakeChannelBasis uP uC uV) i j =
        (satakeChannelBasis uP uC uV)ᵀ i ⬝ᵥ
          (satakeCouplingOp S *ᵥ (satakeChannelBasis uP uC uV)ᵀ j) := fun i j ↦ by
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    change (satakeChannelBasis uP uC uV)ᵀ i ⬝ᵥ
        (satakeCouplingOp S * satakeChannelBasis uP uC uV)ᵀ j = _
    rw [hcol j]
  have hc0 : (satakeChannelBasis uP uC uV)ᵀ 0 = Matrix.vec3 uP 0 0 := by ext x; rfl
  have hc1 : (satakeChannelBasis uP uC uV)ᵀ 1 = Matrix.vec3 0 uC 0 := by ext x; rfl
  have hc2 : (satakeChannelBasis uP uC uV)ᵀ 2 = Matrix.vec3 0 0 uV := by ext x; rfl
  have hVM : uC ⬝ᵥ (S.incidence *ᵥ uP) = uP ⬝ᵥ (S.incidenceᵀ *ᵥ uC) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
  have hMC : uV ⬝ᵥ (S.loop *ᵥ uC) = uC ⬝ᵥ (S.loopᵀ *ᵥ uV) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
  rw [vmcContactMatrix_def, vmcSkewFull_def]
  ext i j; rw [hentry i j]
  fin_cases i <;> fin_cases j <;> simp [hc0, hc1, hc2, Matrix.dotProduct_vec3, hVM, hMC]

end SatakeOperator

/-! ### 5. Gateway Existence vs. Null-Mode Orientation under $L_{VC} \ne 0$
(`\label{prop:LVC_zero}`, `\label{sec:LVC_proof}`) -/

/-- Parity-mandated singularity of the full $3 \times 3$ VMC skew operator: $\det(\mathsf{L}) = 0$
for all $L_{VM}, L_{MC}, L_{VC} \in \mathbb{R}$, including when $L_{VC} \ne 0$. -/
@[simp] theorem det_vmcSkewFull (lVM lMC lVC : ℝ) : (vmcSkewFull lVM lMC lVC).det = 0 := by
  rw [vmcSkewFull_def, Matrix.det_fin_three]; simp; ring

/-- General unnormalized null vector $(L_{MC}, -L_{VC}, L_{VM})^T$ of `vmcSkewFull lVM lMC lVC`. -/
def vmcFullNullVec (lVM lMC lVC : ℝ) : Fin 3 → ℝ := ![lMC, -lVC, lVM]

theorem vmcFullNullVec_def (lVM lMC lVC : ℝ) :
    vmcFullNullVec lVM lMC lVC = ![lMC, -lVC, lVM] := by rfl

@[simp] theorem vmcFullNullVec_zero (lVM lMC lVC : ℝ) : vmcFullNullVec lVM lMC lVC 0 = lMC := by rfl
@[simp] theorem vmcFullNullVec_one (lVM lMC lVC : ℝ) : vmcFullNullVec lVM lMC lVC 1 = -lVC := by rfl
@[simp] theorem vmcFullNullVec_two (lVM lMC lVC : ℝ) : vmcFullNullVec lVM lMC lVC 2 = lVM := by rfl

/-- For every choice of couplings $L_{VM}, L_{MC}, L_{VC} \in \mathbb{R}$,
`vmcFullNullVec lVM lMC lVC` lies in the kernel of `vmcSkewFull lVM lMC lVC`. -/
@[simp] theorem vmcSkewFull_mulVec_vmcFullNullVec (lVM lMC lVC : ℝ) :
    vmcSkewFull lVM lMC lVC *ᵥ vmcFullNullVec lVM lMC lVC = 0 := by
  rw [vmcSkewFull_def, vmcFullNullVec_def]
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- `vmcFullNullVec lVM lMC lVC` vanishes if and only if all three couplings vanish. -/
@[simp] theorem vmcFullNullVec_eq_zero_iff (lVM lMC lVC : ℝ) :
    vmcFullNullVec lVM lMC lVC = 0 ↔ lVM = 0 ∧ lMC = 0 ∧ lVC = 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
    simp only [Pi.zero_apply, vmcFullNullVec_zero, vmcFullNullVec_one, vmcFullNullVec_two,
      neg_eq_zero] at h0 h1 h2
    exact ⟨h2, h0, h1⟩
  · rintro ⟨rfl, rfl, rfl⟩; ext i; fin_cases i <;> simp

/-- Whenever $(L_{VM}, L_{MC}, L_{VC}) \ne (0, 0, 0)$, `vmcFullNullVec lVM lMC lVC` is a non-zero
null eigenvector of `vmcSkewFull lVM lMC lVC`, witnessing persistence of the Gateway mode even when
$L_{VC} \ne 0$. -/
theorem vmcFullNullVec_ne_zero {lVM lMC lVC : ℝ} (h : (lVM, lMC, lVC) ≠ (0, 0, 0)) :
    vmcFullNullVec lVM lMC lVC ≠ 0 := by
  rw [ne_eq, vmcFullNullVec_eq_zero_iff]; rintro ⟨rfl, rfl, rfl⟩; exact h rfl

/-- Orientation criterion: the mechanical component (index $1$) of `vmcFullNullVec lVM lMC lVC`
vanishes—orienting the Gateway null vector strictly within the $V$--$C$ plane—if and only if
$L_{VC} = 0$. -/
theorem vmcFullNullVec_one_eq_zero_iff (lVM lMC lVC : ℝ) :
    vmcFullNullVec lVM lMC lVC 1 = 0 ↔ lVC = 0 := by
  rw [vmcFullNullVec_one, neg_eq_zero]

/-- At $L_{VC} = 0$, normalizing `vmcFullNullVec lVM lMC 0` by $\sqrt{L_{VM}^2 + L_{MC}^2}$
recovers the canonical unit null vector `vmcNullVec lVM lMC` in the $V$--$C$ plane. -/
theorem vmcNullVec_eq_smul_vmcFullNullVec (lVM lMC : ℝ) :
    vmcNullVec lVM lMC = (Real.sqrt (lVM ^ 2 + lMC ^ 2))⁻¹ • vmcFullNullVec lVM lMC 0 := by
  rw [vmcNullVec_def, vmcFullNullVec_def]
  ext i; fin_cases i <;> simp [div_eq_inv_mul]

end Papers.arxiv_2607_18995
