module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Brakensiek, Venkatesan Guruswami,
   Bart M. P. Jansen, Victor Lagerkvist, and Magnus Wahlström, "Super-linear Lower Bounds for CSP
   Non-Redundancy via Shrinking Instances", arXiv:2605.19055 (v2),
   https://arxiv.org/abs/2605.19055. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2605_19055.Defs

/-!
# Super-linear NRD Lower Bounds from Shrinking Instances

Formalization of Section 3 (and Theorem 1.2) of Joshua Brakensiek, Venkatesan Guruswami,
Bart M. P. Jansen, Victor Lagerkvist, and Magnus Wahlström, *"Super-linear Lower Bounds for CSP
Non-Redundancy via Shrinking Instances"* (`arXiv:2605.19055v2`).

## Main declarations

- `IsShrinkingBy`, `IsShrinking`: $(\lambda, \mathcal{I})$-shrinking and $\lambda$-shrinking
  partite hypergraphs and monotonicity APIs.
- `PartiteHypergraph.projHypergraph`: the $\mathcal{I}$-projection hypergraph
  $\mathrm{pr}_{\mathcal{I}}(H)$ and its vertex-part and edge-set characterizations.
- `IsCondNonRedundant.projHypergraph`: preservation of conditional non-redundancy and edge count
  under $\mathcal{I}$-projection when $P \mid Q$ is an $\mathcal{I}$-substructure of $R \mid S$.
- `condNrd_lower_bound_of_shrinking`, `condNrd_lower_bound_of_isShrinkingBy`,
  `nrd_lower_bound_of_isShrinkingBy`: super-linear conditional and standard non-redundancy lower
  bounds $\mathrm{NRD}(R \mid S, n) = \Omega(n^{1/(1-\varepsilon)})$ from families of shrinking
  instances.
- `condNrd_lower_bound_of_substructure`: polynomial lower-bound transfer
  $\mathrm{NRD}(R \mid S, n) = \Omega(n^{\alpha/c})$ for bounded-arity $\mathcal{I}$-substructures.

## Source correspondence

- `\label{def:shrink}` (Section 3): `IsShrinkingBy`, `IsShrinking`
- `\label{def:projection-hypergraph}` (Section 3): `PartiteHypergraph.projHypergraph`
- `\label{lemma:projection-NRD}` (Section 3): `IsCondNonRedundant.projHypergraph`
- `\label{thm:shrink-lb}` (Section 3) and `\label{thm:main}` (Section 1):
  `condNrd_lower_bound_of_shrinking`, `condNrd_lower_bound_of_isShrinkingBy`,
  `nrd_lower_bound_of_isShrinkingBy`
- `\label{cor:richness}` (Section 3): `condNrd_lower_bound_of_substructure`

## Formalization notes

1. **Theorem 3.5 (`\label{thm:shrink-lb}`, `ipec26-full.tex:729-754`, `arXiv:2605.19055v2`)**:
   In `arXiv:2605.19055v2`, condition (1) states that $H_i$ is
   $(C_1 \cdot \lvert E_i\rvert^{\varepsilon}, \mathcal{I})$-shrinking (matching the proof bound
   $n_i \le (r_2 / C_1) \lvert E_i\rvert^{1-\varepsilon}$). However, condition (2)
   ($1 \le \lvert E_{i+1}\rvert / \lvert E_i\rvert \le C_2$) still omits
   $\lvert E_i\rvert \to \infty$, allowing constant $1$-edge sequences under which
   $\mathrm{NRD}(R \mid S, n)$ need not grow as $\Omega(n^{1/(1-\varepsilon)})$ (see
   `erratum_thm35_constant_seq_counterexample`). Therefore
   `condNrd_lower_bound_of_isShrinkingBy` takes
   `IsShrinkingBy (H i) (C₁ * ((H i).edges.card : ℝ) ^ ε) (Set.range I)` together with
   `Filter.Tendsto (fun i ↦ (H i).edges.card) Filter.atTop Filter.atTop` (and
   `condNrd_lower_bound_of_shrinking` takes the equivalent bound
   $\lvert \pi_{I_j} E_i\rvert \le C_1 \lvert E_i\rvert^{1-\varepsilon}$ with `Filter.Tendsto`).
-/

public section

namespace Papers.arxiv_2605_19055

/-! ### Shrinking Instances and Projection Hypergraphs -/

/-- A partite hypergraph `H` is `(lam, ℐ)`-shrinking if `1 ≤ lam` and projecting `H` onto any
coordinate subset `I ∈ ℐ` shrinks the edge count by at least a factor of `lam`. -/
@[expose] def IsShrinkingBy {ι : Type*} {V : ι → Type*}
    (H : PartiteHypergraph ι V) (lam : ℝ) (ℐ : Set (Finset ι)) : Prop :=
  1 ≤ lam ∧ ∀ I ∈ ℐ, ((H.proj I).edges.card : ℝ) ≤ (H.edges.card : ℝ) / lam

/-- A partite hypergraph `H` is `lam`-shrinking if it is `(lam, ℐ)`-shrinking for the family
`ℐ = {I | I ≠ Finset.univ}` of all proper subsets of coordinate parts. -/
@[expose] def IsShrinking {ι : Type*} [Fintype ι] {V : ι → Type*}
    (H : PartiteHypergraph ι V) (lam : ℝ) : Prop :=
  IsShrinkingBy H lam {I | I ≠ Finset.univ}

/-- Definitional unfolding of `IsShrinkingBy`. -/
theorem isShrinkingBy_def {ι : Type*} {V : ι → Type*}
    (H : PartiteHypergraph ι V) (lam : ℝ) (ℐ : Set (Finset ι)) :
    IsShrinkingBy H lam ℐ ↔
      1 ≤ lam ∧ ∀ I ∈ ℐ, ((H.proj I).edges.card : ℝ) ≤ (H.edges.card : ℝ) / lam := Iff.rfl

/-- Definitional unfolding of `IsShrinking`. -/
theorem isShrinking_def {ι : Type*} [Fintype ι] {V : ι → Type*}
    (H : PartiteHypergraph ι V) (lam : ℝ) :
    IsShrinking H lam ↔ IsShrinkingBy H lam {I | I ≠ Finset.univ} := Iff.rfl

/-- Decreasing the shrinkage factor `lam` (while keeping `1 ≤ lam₁`) preserves `IsShrinkingBy`. -/
theorem IsShrinkingBy.mono_lam {ι : Type*} {V : ι → Type*}
    {H : PartiteHypergraph ι V} {lam₁ lam₂ : ℝ} {ℐ : Set (Finset ι)}
    (h : IsShrinkingBy H lam₂ ℐ) (h1 : 1 ≤ lam₁) (hle : lam₁ ≤ lam₂) :
    IsShrinkingBy H lam₁ ℐ :=
  ⟨h1, fun I hI ↦ (h.2 I hI).trans <|
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) (zero_lt_one.trans_le h1) hle⟩

/-- Decreasing the shrinkage factor `lam` (while keeping `1 ≤ lam₁`) preserves `IsShrinking`. -/
theorem IsShrinking.mono_lam {ι : Type*} [Fintype ι] {V : ι → Type*}
    {H : PartiteHypergraph ι V} {lam₁ lam₂ : ℝ}
    (h : IsShrinking H lam₂) (h1 : 1 ≤ lam₁) (hle : lam₁ ≤ lam₂) :
    IsShrinking H lam₁ :=
  IsShrinkingBy.mono_lam h h1 hle

/-- A `lam`-shrinking partite hypergraph is `(lam, ℐ)`-shrinking for any family `ℐ` of proper
coordinate subsets. -/
theorem IsShrinking.isShrinkingBy_of_ne_univ {ι : Type*} [Fintype ι]
    {V : ι → Type*} {H : PartiteHypergraph ι V} {lam : ℝ} {ℐ : Set (Finset ι)}
    (h : IsShrinking H lam) (hℐ : ∀ I ∈ ℐ, I ≠ Finset.univ) :
    IsShrinkingBy H lam ℐ :=
  ⟨h.1, fun I hI ↦ h.2 I (hℐ I hI)⟩

/-- The `ι₂`-partite projection hypergraph `pr_I H` whose `j`-th vertex part is the set of
projected edges `(H.proj (I j)).edges` and whose edges are tuples `(π_{I j} e)_j` for
`e ∈ H.edges`. -/
@[expose] noncomputable def PartiteHypergraph.projHypergraph {ι₁ ι₂ : Type*} {V : ι₁ → Type*}
    (H : PartiteHypergraph ι₁ V) (I : ι₂ → Finset ι₁) :
    PartiteHypergraph ι₂ (fun j ↦ ↥(H.proj (I j)).edges) := by
  classical
  exact { edges := H.edges.attach.image fun e j ↦
    ⟨fun i : I j ↦ e.1 i.1, (H.mem_proj_edges (I j) _).mpr ⟨e.1, e.2, rfl⟩⟩ }

/-- The cardinality of the `j`-th vertex part of `H.projHypergraph I` equals
`(H.proj (I j)).edges.card`. -/
theorem PartiteHypergraph.projHypergraph_vertex_card {ι₁ ι₂ : Type*} {V : ι₁ → Type*}
    (H : PartiteHypergraph ι₁ V) (I : ι₂ → Finset ι₁) (j : ι₂) :
    Fintype.card ↥(H.proj (I j)).edges = (H.proj (I j)).edges.card :=
  Fintype.card_coe _

/-- Characterization of edge membership in `PartiteHypergraph.projHypergraph`. -/
@[simp]
theorem PartiteHypergraph.mem_projHypergraph_edges {ι₁ ι₂ : Type*} {V : ι₁ → Type*}
    (H : PartiteHypergraph ι₁ V) (I : ι₂ → Finset ι₁)
    (e : (j : ι₂) → ↥(H.proj (I j)).edges) :
    e ∈ (H.projHypergraph I).edges ↔
      ∃ e' ∈ H.edges, ∀ j : ι₂, (fun i : I j ↦ e' i.1) = (e j).1 := by
  classical
  unfold PartiteHypergraph.projHypergraph
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨e', he'⟩, -, rfl⟩
    exact ⟨e', he', fun _ ↦ rfl⟩
  · rintro ⟨e', he', h⟩
    refine ⟨⟨e', he'⟩, Finset.mem_attach _ _, funext fun j ↦ Subtype.ext (h j)⟩

/-- Projecting a partite hypergraph along `I` does not increase the number of edges. -/
theorem PartiteHypergraph.card_projHypergraph_edges_le {ι₁ ι₂ : Type*} {V : ι₁ → Type*}
    (H : PartiteHypergraph ι₁ V) (I : ι₂ → Finset ι₁) :
    (H.projHypergraph I).edges.card ≤ H.edges.card := by
  classical
  unfold PartiteHypergraph.projHypergraph
  exact Finset.card_image_le.trans (Finset.card_attach.le)

/-! ### Preservation of Conditional Non-Redundancy under Projection -/

/-- If `P | Q` is an `I`-substructure of `R | S` and `H` is a `(P | Q)`-conditionally
non-redundant partite hypergraph, then `H.projHypergraph I` is `(R | S)`-conditionally
non-redundant and has the same number of hyperedges as `H`. -/
theorem IsCondNonRedundant.projHypergraph {ι₁ ι₂ D₁ D₂ : Type*} {V : ι₁ → Type*}
    {P Q : Set (ι₁ → D₁)} {R S : Set (ι₂ → D₂)} {I : ι₂ → Finset ι₁}
    {H : PartiteHypergraph ι₁ V}
    (h : IsCondNonRedundant P Q H.toUniform) (hsub : IsSubstructure P Q R S I) :
    IsCondNonRedundant R S (H.projHypergraph I).toUniform ∧
      (H.projHypergraph I).edges.card = H.edges.card := by
  classical
  obtain ⟨g, hgP, hgQP⟩ := (isSubstructure_def P Q R S I).mp hsub
  have hpart := (isCondNonRedundant_toUniform_iff P Q H).mp h
  have hinj_proj : ∀ (e₁ e₂ : (i : ι₁) → V i), e₁ ∈ H.edges → e₂ ∈ H.edges →
      (∀ j : ι₂, (fun i : I j ↦ e₁ i.1) = (fun i : I j ↦ e₂ i.1)) → e₁ = e₂ := by
    intro e₁ e₂ he₁ he₂ hproj
    by_contra hne
    obtain ⟨ψ, hother, hself⟩ := hpart e₁ he₁
    have h1 : (fun j : ι₂ ↦ g j (projTuple (I j) (fun i ↦ ψ i (e₁ i)))) ∈ S \ R :=
      hgQP (fun i ↦ ψ i (e₁ i)) hself
    have h2 : (fun j : ι₂ ↦ g j (projTuple (I j) (fun i ↦ ψ i (e₂ i)))) ∈ R :=
      hgP (fun i ↦ ψ i (e₂ i)) (hother e₂ he₂ (Ne.symm hne))
    have heq : (fun j : ι₂ ↦ g j (projTuple (I j) (fun i ↦ ψ i (e₁ i)))) =
        (fun j : ι₂ ↦ g j (projTuple (I j) (fun i ↦ ψ i (e₂ i)))) := by
      funext j
      congr 1
      funext u
      exact congrArg (ψ u.1) (congr_fun (hproj j) u)
    exact h1.2 (heq ▸ h2)
  refine ⟨?_, ?_⟩
  · rw [isCondNonRedundant_toUniform_iff]
    intro e_proj he_proj
    obtain ⟨e, he, he_eq⟩ := (H.mem_projHypergraph_edges I e_proj).mp he_proj
    obtain ⟨ψ, hother, hself⟩ := hpart e he
    refine ⟨fun j t ↦ g j (fun u : I j ↦ ψ u.1 (t.1 u)), fun e_proj' he_proj' hne ↦ ?_, ?_⟩
    · obtain ⟨e', he', he_eq'⟩ := (H.mem_projHypergraph_edges I e_proj').mp he_proj'
      have hee' : e' ≠ e := fun h_eq ↦ hne <| funext fun j ↦ Subtype.ext <| by
        rw [← he_eq' j, ← he_eq j, h_eq]
      have hcomp : (fun j : ι₂ ↦ g j (fun u : I j ↦ ψ u.1 ((e_proj' j).1 u))) =
          (fun j : ι₂ ↦ g j (projTuple (I j) (fun i ↦ ψ i (e' i)))) := by
        funext j; congr 1; funext u; exact congrArg (ψ u.1) (congr_fun (he_eq' j).symm u)
      rw [hcomp]
      exact hgP _ (hother e' he' hee')
    · have hcomp : (fun j : ι₂ ↦ g j (fun u : I j ↦ ψ u.1 ((e_proj j).1 u))) =
          (fun j : ι₂ ↦ g j (projTuple (I j) (fun i ↦ ψ i (e i)))) := by
        funext j; congr 1; funext u; exact congrArg (ψ u.1) (congr_fun (he_eq j).symm u)
      rw [hcomp]
      exact hgQP _ hself
  · unfold PartiteHypergraph.projHypergraph
    rw [Finset.card_image_of_injective]
    · simp
    · intro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ h_eq
      exact Subtype.ext <| hinj_proj e₁ e₂ he₁ he₂ fun j ↦
        congrArg Subtype.val (congr_fun h_eq j)

/-! ### Super-Linear Lower Bounds from Shrinking Families -/

/-- Super-linear conditional non-redundancy lower bound from an unbounded family of shrinking
instances with bounded consecutive edge growth. -/
theorem condNrd_lower_bound_of_shrinking {ι₁ ι₂ D₁ D₂ : Type*}
    [Finite ι₂]
    {P Q : Set (ι₁ → D₁)} {R S : Set (ι₂ → D₂)} {I : ι₂ → Finset ι₁}
    (hsub : IsSubstructure P Q R S I)
    {V : ℕ → ι₁ → Type*}
    (H : ∀ i : ℕ, PartiteHypergraph ι₁ (V i))
    (hH : ∀ i : ℕ, IsCondNonRedundant P Q (H i).toUniform)
    {C₁ C₂ ε : ℝ} (hC₁ : 0 < C₁) (hC₂ : 1 ≤ C₂) (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hcard_pos : ∀ i : ℕ, 1 ≤ (H i).edges.card)
    (hshrink : ∀ (i : ℕ) (j : ι₂),
      (((H i).proj (I j)).edges.card : ℝ) ≤ C₁ * ((H i).edges.card : ℝ) ^ (1 - ε))
    (hgrowth : ∀ i : ℕ,
      ((H i).edges.card : ℝ) ≤ ((H (i + 1)).edges.card : ℝ) ∧
        ((H (i + 1)).edges.card : ℝ) ≤ C₂ * ((H i).edges.card : ℝ))
    (htend : Filter.Tendsto (fun i ↦ (H i).edges.card) Filter.atTop Filter.atTop) :
    ∃ c > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, c * (n : ℝ) ^ (1 / (1 - ε)) ≤ (condNrd R S n : ℝ) := by
  classical
  let _ : Fintype ι₂ := Fintype.ofFinite ι₂
  by_cases hι₂ : Nonempty ι₂
  · obtain ⟨j₀⟩ := hι₂
    have hnonempty_D₂ : Nonempty D₂ := by
      obtain ⟨hproj₀, hcard₀⟩ := (hH 0).projHypergraph hsub
      have hpos₀ : 0 < ((H 0).projHypergraph I).toUniform.edges.card := by
        rw [PartiteHypergraph.card_toUniform_edges, hcard₀]
        exact hcard_pos 0
      obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp hpos₀
      obtain ⟨ψ, -, hself⟩ := hproj₀ e₀ he₀
      exact ⟨ψ (e₀ j₀)⟩
    let m : ℕ → ℝ := fun i ↦ ((H i).edges.card : ℝ)
    let r₂ : ℝ := (Fintype.card ι₂ : ℝ)
    let K : ℝ := r₂ * C₁
    have hr₂_pos : 0 < r₂ := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨j₀⟩)
    have hK_pos : 0 < K := mul_pos hr₂_pos hC₁
    have hC₂_pos : 0 < C₂ := zero_lt_one.trans_le hC₂
    have h1mε_pos : 0 < 1 - ε := sub_pos.mpr hε₁
    have h1mε_ne : 1 - ε ≠ 0 := ne_of_gt h1mε_pos
    have hexp_pos : 0 < 1 / (1 - ε) := div_pos zero_lt_one h1mε_pos
    have hm_ge_one : ∀ i : ℕ, 1 ≤ m i := fun i ↦ by dsimp only [m]; exact_mod_cast hcard_pos i
    have hm_nonneg : ∀ i : ℕ, 0 ≤ m i := fun i ↦ zero_le_one.trans (hm_ge_one i)
    have hverts_le : ∀ i : ℕ,
        (Fintype.card (Σ j : ι₂, ↥((H i).proj (I j)).edges) : ℝ) ≤ K * (m i) ^ (1 - ε) := by
      intro i
      rw [Fintype.card_sigma]
      push_cast
      calc
        ∑ j : ι₂, (Fintype.card ↥((H i).proj (I j)).edges : ℝ)
            = ∑ j : ι₂, (((H i).proj (I j)).edges.card : ℝ) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [PartiteHypergraph.projHypergraph_vertex_card]
        _ ≤ ∑ _j : ι₂, C₁ * (m i) ^ (1 - ε) :=
              Finset.sum_le_sum fun j _ ↦ hshrink i j
        _ = K * (m i) ^ (1 - ε) := by
              simp [K, r₂, mul_assoc]
    let B_const : ℝ := K * C₂ ^ (1 - ε)
    have hB_pos : 0 < B_const := mul_pos hK_pos (Real.rpow_pos_of_pos hC₂_pos _)
    refine ⟨(B_const ^ (1 / (1 - ε)))⁻¹, inv_pos.mpr (Real.rpow_pos_of_pos hB_pos _),
      Nat.ceil (K * m 0), fun n hn ↦ ?_⟩
    have hm0_pow : (m 0) ^ (1 - ε) ≤ m 0 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (hm_ge_one 0) (sub_le_self 1 hε₀.le)
    have hn_ge_0 : K * (m 0) ^ (1 - ε) ≤ (n : ℝ) := by
      calc
        K * (m 0) ^ (1 - ε) ≤ K * m 0 := mul_le_mul_of_nonneg_left hm0_pow hK_pos.le
        _ ≤ (Nat.ceil (K * m 0) : ℝ) := Nat.le_ceil _
        _ ≤ (n : ℝ) := by exact_mod_cast hn
    have hex_above : ∃ k : ℕ, ¬ (K * (m k) ^ (1 - ε) ≤ (n : ℝ)) := by
      let B : ℕ := Nat.ceil (((n : ℝ) / K) ^ (1 / (1 - ε))) + 1
      obtain ⟨k, hk⟩ := ((Filter.tendsto_atTop.mp htend) B).exists
      refine ⟨k, fun hle ↦ ?_⟩
      have hmk_gt : ((n : ℝ) / K) ^ (1 / (1 - ε)) < m k := by
        have hlt_B : ((n : ℝ) / K) ^ (1 / (1 - ε)) < (B : ℝ) := by
          dsimp only [B]
          push_cast
          linarith [Nat.le_ceil (((n : ℝ) / K) ^ (1 / (1 - ε)))]
        exact hlt_B.trans_le (by dsimp only [m]; exact_mod_cast hk)
      have hpow_lt : (n : ℝ) / K < (m k) ^ (1 - ε) := by
        have h1 := Real.rpow_lt_rpow (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg n) hK_pos.le) _)
          hmk_gt h1mε_pos
        rwa [← Real.rpow_mul (div_nonneg (Nat.cast_nonneg n) hK_pos.le),
          one_div_mul_cancel h1mε_ne, Real.rpow_one] at h1
      linarith [(div_lt_iff₀ hK_pos).mp hpow_lt]
    have hk_ne_zero : Nat.find hex_above ≠ 0 := by
      intro hzero
      have hspec := Nat.find_spec hex_above
      rw [hzero] at hspec
      exact hspec hn_ge_0
    obtain ⟨i, hi_eq⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne_zero
    have hi_le : K * (m i) ^ (1 - ε) ≤ (n : ℝ) :=
      not_not.mp (Nat.find_min hex_above (hi_eq ▸ Nat.lt_succ_self i))
    have hi_succ_gt : (n : ℝ) < K * (m (i + 1)) ^ (1 - ε) := by
      have hspec := Nat.find_spec hex_above
      rw [hi_eq] at hspec
      exact lt_of_not_ge hspec
    have hm_le_cond : m i ≤ (condNrd R S n : ℝ) := by
      obtain ⟨hproj_nr, hproj_card⟩ := (hH i).projHypergraph hsub
      have hcard_eq : ((H i).projHypergraph I).toUniform.edges.card = (H i).edges.card := by
        rw [PartiteHypergraph.card_toUniform_edges, hproj_card]
      have hverts_nat : Fintype.card (Σ j : ι₂, ↥((H i).proj (I j)).edges) ≤ n := by
        exact_mod_cast (hverts_le i).trans hi_le
      have hle_nat := hproj_nr.card_le_condNrd_of_le hverts_nat
      rw [hcard_eq] at hle_nat
      dsimp only [m]
      exact_mod_cast hle_nat
    have hsucc_pow : (m (i + 1)) ^ (1 - ε) ≤ C₂ ^ (1 - ε) * (m i) ^ (1 - ε) := by
      calc
        (m (i + 1)) ^ (1 - ε) ≤ (C₂ * m i) ^ (1 - ε) :=
          Real.rpow_le_rpow (hm_nonneg (i + 1)) (hgrowth i).2 h1mε_pos.le
        _ = C₂ ^ (1 - ε) * (m i) ^ (1 - ε) :=
          Real.mul_rpow hC₂_pos.le (hm_nonneg i)
    have hn_lt_B : (n : ℝ) < B_const * (m i) ^ (1 - ε) := by
      calc
        (n : ℝ) < K * (m (i + 1)) ^ (1 - ε) := hi_succ_gt
        _ ≤ K * (C₂ ^ (1 - ε) * (m i) ^ (1 - ε)) :=
          mul_le_mul_of_nonneg_left hsucc_pow hK_pos.le
        _ = B_const * (m i) ^ (1 - ε) := by simp [B_const, mul_assoc]
    have hdiv_le : (n : ℝ) / B_const ≤ (m i) ^ (1 - ε) :=
      (div_le_iff₀' hB_pos).mpr hn_lt_B.le
    have hfinal : (B_const ^ (1 / (1 - ε)))⁻¹ * (n : ℝ) ^ (1 / (1 - ε)) ≤ m i := by
      have hr := Real.rpow_le_rpow (div_nonneg (Nat.cast_nonneg n) hB_pos.le) hdiv_le hexp_pos.le
      rw [Real.div_rpow (Nat.cast_nonneg n) hB_pos.le,
        ← Real.rpow_mul (hm_nonneg i), mul_one_div_cancel h1mε_ne, Real.rpow_one,
        div_eq_inv_mul] at hr
      exact hr
    exact hfinal.trans hm_le_cond
  · have : IsEmpty ι₂ := not_nonempty_iff.mp hι₂
    obtain ⟨i, hi⟩ := ((Filter.tendsto_atTop.mp htend) 2).exists
    have hle1 : (H i).edges.card ≤ 1 := by
      rw [← ((hH i).projHypergraph hsub).2]
      exact Finset.card_le_one.mpr fun _ _ _ _ ↦ Subsingleton.elim _ _
    omega

/-- Super-linear conditional non-redundancy lower bound stated directly in terms of
`IsShrinkingBy` with shrinkage parameter `C₁ * |E_i|^ε`. -/
theorem condNrd_lower_bound_of_isShrinkingBy {ι₁ ι₂ D₁ D₂ : Type*}
    [Finite ι₂]
    {P Q : Set (ι₁ → D₁)} {R S : Set (ι₂ → D₂)} {I : ι₂ → Finset ι₁}
    (hsub : IsSubstructure P Q R S I)
    {V : ℕ → ι₁ → Type*}
    (H : ∀ i : ℕ, PartiteHypergraph ι₁ (V i))
    (hH : ∀ i : ℕ, IsCondNonRedundant P Q (H i).toUniform)
    {C₁ C₂ ε : ℝ} (hC₁ : 0 < C₁) (hC₂ : 1 ≤ C₂) (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hshrink : ∀ i : ℕ, IsShrinkingBy (H i) (C₁ * ((H i).edges.card : ℝ) ^ ε) (Set.range I))
    (hgrowth : ∀ i : ℕ,
      ((H i).edges.card : ℝ) ≤ ((H (i + 1)).edges.card : ℝ) ∧
        ((H (i + 1)).edges.card : ℝ) ≤ C₂ * ((H i).edges.card : ℝ))
    (htend : Filter.Tendsto (fun i ↦ (H i).edges.card) Filter.atTop Filter.atTop) :
    ∃ c > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, c * (n : ℝ) ^ (1 / (1 - ε)) ≤ (condNrd R S n : ℝ) := by
  have hcard_pos : ∀ i : ℕ, 1 ≤ (H i).edges.card := by
    intro i
    by_contra hlt
    have hzero : (H i).edges.card = 0 := by omega
    have hlam := (hshrink i).1
    rw [hzero, Nat.cast_zero, Real.zero_rpow (ne_of_gt hε₀), mul_zero] at hlam
    linarith
  have hshrink' : ∀ (i : ℕ) (j : ι₂),
      (((H i).proj (I j)).edges.card : ℝ) ≤ C₁⁻¹ * ((H i).edges.card : ℝ) ^ (1 - ε) := by
    intro i j
    have hle := (hshrink i).2 (I j) ⟨j, rfl⟩
    have hm_pos : (0 : ℝ) < ((H i).edges.card : ℝ) := Nat.cast_pos.mpr (hcard_pos i)
    refine hle.trans (le_of_eq ?_)
    rw [Real.rpow_sub hm_pos, Real.rpow_one, div_eq_mul_inv, mul_inv, div_eq_mul_inv]
    ring
  exact condNrd_lower_bound_of_shrinking hsub H hH (inv_pos.mpr hC₁) hC₂ hε₀ hε₁
    hcard_pos hshrink' hgrowth htend

/-- Unconditional specialization of `condNrd_lower_bound_of_isShrinkingBy`:
if `P | Set.univ` is an `I`-substructure of `R | Set.univ` and `P` admits an unbounded family of
`(|E_i|^ε, Set.range I)`-shrinking non-redundant instances with bounded consecutive edge growth,
then `nrd R n = Ω(n^{1 / (1 - ε)})`. -/
theorem nrd_lower_bound_of_isShrinkingBy {ι₁ ι₂ D₁ D₂ : Type*}
    [Finite ι₂]
    {P : Set (ι₁ → D₁)} {R : Set (ι₂ → D₂)} {I : ι₂ → Finset ι₁}
    (hsub : IsSubstructure P Set.univ R Set.univ I)
    {V : ℕ → ι₁ → Type*}
    (H : ∀ i : ℕ, PartiteHypergraph ι₁ (V i))
    (hH : ∀ i : ℕ, IsNonRedundant P (H i).toUniform)
    {C₂ ε : ℝ} (hC₂ : 1 ≤ C₂) (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hshrink : ∀ i : ℕ, IsShrinkingBy (H i) (((H i).edges.card : ℝ) ^ ε) (Set.range I))
    (hgrowth : ∀ i : ℕ,
      ((H i).edges.card : ℝ) ≤ ((H (i + 1)).edges.card : ℝ) ∧
        ((H (i + 1)).edges.card : ℝ) ≤ C₂ * ((H i).edges.card : ℝ))
    (htend : Filter.Tendsto (fun i ↦ (H i).edges.card) Filter.atTop Filter.atTop) :
    ∃ c > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, c * (n : ℝ) ^ (1 / (1 - ε)) ≤ (nrd R n : ℝ) := by
  simpa only [nrd_def, one_mul] using
    condNrd_lower_bound_of_isShrinkingBy hsub H (fun i ↦ (isNonRedundant_def P _).mp (hH i))
      zero_lt_one hC₂ hε₀ hε₁ (fun i ↦ by simpa only [one_mul] using hshrink i) hgrowth htend

/-! ### Lower-Bound Transfer for Bounded-Arity Substructures -/

private lemma condNrd_le_one_of_forall_eq_empty {ι₁ ι₂ D₁ D₂ : Type*}
    {P Q : Set (ι₁ → D₁)} {R S : Set (ι₂ → D₂)} {I : ι₂ → Finset ι₁}
    (hI_empty : ∀ j : ι₂, I j = ∅) (hsub : IsSubstructure P Q R S I) (n : ℕ) :
    condNrd P Q n ≤ 1 := by
  apply condNrd_le_of_forall
  intro H hH
  let Hp := PartiteHypergraph.ofUniform H
  have hproj_card := ((isCondNonRedundant_ofUniform hH).projHypergraph hsub).2
  have hsub_empty : ∀ j : ι₂, Subsingleton ↥(Hp.proj (I j)).edges := fun j ↦ by
    refine ⟨fun a b ↦ Subtype.ext (funext fun u ↦ ?_)⟩
    have hu : u.1 ∈ (∅ : Finset ι₁) := hI_empty j ▸ u.2
    exact absurd hu (Finset.notMem_empty u.1)
  have hpi_sub : Subsingleton ((j : ι₂) → ↥(Hp.proj (I j)).edges) :=
    ⟨fun f g ↦ funext fun j ↦ @Subsingleton.elim _ (hsub_empty j) (f j) (g j)⟩
  have hcard_le : (Hp.projHypergraph I).edges.card ≤ 1 :=
    Finset.card_le_one.mpr fun a _ b _ ↦ @Subsingleton.elim _ hpi_sub a b
  rw [← PartiteHypergraph.ofUniform_edges H, ← hproj_card]
  exact hcard_le

private lemma condNrd_lower_bound_of_substructure_gt {ι₁ ι₂ D₁ D₂ : Type*}
    [Finite ι₁] [Finite ι₂]
    {P Q : Set (ι₁ → D₁)} {R S : Set (ι₂ → D₂)} {I : ι₂ → Finset ι₁}
    {c : ℕ} (hc_pos : 0 < c) (hc : ∀ j : ι₂, (I j).card ≤ c)
    (hsub : IsSubstructure P Q R S I)
    {c₀ α : ℝ} (hc₀ : 0 < c₀) (hαc : (c : ℝ) < α)
    (hN₀ : ∃ N₀ : ℕ, ∀ n ≥ N₀, c₀ * (n : ℝ) ^ α ≤ (condNrd P Q n : ℝ)) :
    ∃ c₁ > 0, ∃ N₁ : ℕ, ∀ n ≥ N₁, c₁ * (n : ℝ) ^ (α / (c : ℝ)) ≤ (condNrd R S n : ℝ) := by
  classical
  let _ : Fintype ι₁ := Fintype.ofFinite ι₁
  obtain ⟨N₀, hbound⟩ := hN₀
  have hc_real : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc_pos
  have h1_le_c : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc_pos
  have hα : 0 < α := hc_real.trans hαc
  have h1_lt_α : 1 < α := h1_le_c.trans_lt hαc
  let k₀ : ℕ := max N₀ (max 1 (Nat.ceil ((2 / c₀) ^ (1 / α)) + 1))
  let k : ℕ → ℕ := fun i ↦ i + k₀
  let m : ℕ → ℕ := fun i ↦ Nat.ceil (c₀ * (k i : ℝ) ^ α)
  have hk_ge_N₀ : ∀ i : ℕ, N₀ ≤ k i := fun i ↦ (le_max_left _ _).trans (Nat.le_add_left k₀ i)
  have hk_ge_one : ∀ i : ℕ, 1 ≤ k i := fun i ↦
    ((le_max_left _ _).trans (le_max_right _ _)).trans (Nat.le_add_left k₀ i)
  have hm_gt_two : ∀ i : ℕ, 2 < c₀ * (k i : ℝ) ^ α := by
    intro i
    let x : ℝ := (2 / c₀) ^ (1 / α)
    have hx_nonneg : 0 ≤ x := Real.rpow_nonneg (div_nonneg (by norm_num) hc₀.le) _
    have hki_gt : x < (k i : ℝ) := by
      have h1 : x ≤ (Nat.ceil x : ℝ) := Nat.le_ceil x
      have h2 : Nat.ceil x + 1 ≤ k i :=
        ((le_max_right _ _).trans (le_max_right _ _)).trans (Nat.le_add_left k₀ i)
      have h3 : (Nat.ceil x : ℝ) + 1 ≤ (k i : ℝ) := by exact_mod_cast h2
      linarith
    have hpow := Real.rpow_lt_rpow hx_nonneg hki_gt hα
    rw [← Real.rpow_mul (div_nonneg (by norm_num) hc₀.le),
      one_div_mul_cancel (ne_of_gt hα), Real.rpow_one] at hpow
    exact (div_lt_iff₀' hc₀).mp hpow
  have hm_ge_one : ∀ i : ℕ, 1 ≤ m i := by
    intro i
    have h1 : (2 : ℝ) < (m i : ℝ) := (hm_gt_two i).trans_le (Nat.le_ceil _)
    have h2 : 2 < m i := by exact_mod_cast h1
    omega
  have hex_H : ∀ i : ℕ, ∃ Hi : PartiteHypergraph ι₁ (fun _ ↦ Fin (k i)),
      IsCondNonRedundant P Q Hi.toUniform ∧ Hi.edges.card = m i := by
    intro i
    obtain ⟨Hfull, hHfull_nr, hHfull_card⟩ :=
      exists_isCondNonRedundant_card_eq_condNrd P Q (k i)
    have hm_le_cond : m i ≤ condNrd P Q (k i) :=
      Nat.ceil_le.mpr (hbound (k i) (hk_ge_N₀ i))
    obtain ⟨Esub, hEsub_sub, hEsub_card⟩ :=
      Finset.exists_subset_card_eq (hm_le_cond.trans_eq hHfull_card.symm)
    let Htrim : UniformHypergraph ι₁ (Fin (k i)) := { edges := Esub }
    refine ⟨PartiteHypergraph.ofUniform Htrim,
      isCondNonRedundant_ofUniform (hHfull_nr.mono_edges hEsub_sub), ?_⟩
    simpa [Htrim] using hEsub_card
  let H : ∀ i : ℕ, PartiteHypergraph ι₁ (fun _ ↦ Fin (k i)) := fun i ↦ (hex_H i).choose
  have hH_nr : ∀ i : ℕ, IsCondNonRedundant P Q (H i).toUniform :=
    fun i ↦ (hex_H i).choose_spec.1
  have hH_card : ∀ i : ℕ, (H i).edges.card = m i :=
    fun i ↦ (hex_H i).choose_spec.2
  let ε : ℝ := 1 - (c : ℝ) / α
  have hdiv_pos : 0 < (c : ℝ) / α := div_pos hc_real hα
  have hdiv_lt_one : (c : ℝ) / α < 1 := (div_lt_one hα).mpr hαc
  have hε₀ : 0 < ε := sub_pos.mpr hdiv_lt_one
  have hε₁ : ε < 1 := sub_lt_self 1 hdiv_pos
  have h1mε : 1 - ε = (c : ℝ) / α := by simp [ε]
  let C₁ : ℝ := 1 / c₀ ^ ((c : ℝ) / α)
  have hC₁ : 0 < C₁ := div_pos zero_lt_one (Real.rpow_pos_of_pos hc₀ _)
  let C₂ : ℝ := 2 ^ α + 1
  have hC₂ : 1 ≤ C₂ := by
    have h2pow : (0 : ℝ) ≤ 2 ^ α := Real.rpow_nonneg (by norm_num) _
    linarith
  have hshrink : ∀ (i : ℕ) (j : ι₂),
      (((H i).proj (I j)).edges.card : ℝ) ≤ C₁ * ((H i).edges.card : ℝ) ^ (1 - ε) := by
    intro i j
    have hproj_le_univ : ((H i).proj (I j)).edges.card ≤ Fintype.card ((u : I j) → Fin (k i)) :=
      Finset.card_le_univ _
    rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin] at hproj_le_univ
    have hpow_nat : (k i) ^ (I j).card ≤ (k i) ^ c :=
      Nat.pow_le_pow_right (hk_ge_one i) (hc j)
    have hproj_le_kc : (((H i).proj (I j)).edges.card : ℝ) ≤ (k i : ℝ) ^ (c : ℝ) := by
      have h1 : (((H i).proj (I j)).edges.card : ℝ) ≤ ((k i) ^ c : ℕ) :=
        by exact_mod_cast hproj_le_univ.trans hpow_nat
      simpa [Real.rpow_natCast] using h1
    have hki_le_m : (k i : ℝ) ^ α ≤ (m i : ℝ) / c₀ :=
      (le_div_iff₀' hc₀).mpr (Nat.le_ceil _)
    have hki_rpow := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      hki_le_m hdiv_pos.le
    rw [← Real.rpow_mul (Nat.cast_nonneg _), mul_div_cancel₀ _ (ne_of_gt hα),
      Real.div_rpow (Nat.cast_nonneg _) hc₀.le] at hki_rpow
    refine hproj_le_kc.trans (hki_rpow.trans_eq ?_)
    rw [hH_card i, h1mε]
    simp [C₁, div_eq_mul_inv, mul_comm]
  have hgrowth : ∀ i : ℕ,
      ((H i).edges.card : ℝ) ≤ ((H (i + 1)).edges.card : ℝ) ∧
        ((H (i + 1)).edges.card : ℝ) ≤ C₂ * ((H i).edges.card : ℝ) := by
    intro i
    rw [hH_card i, hH_card (i + 1)]
    have hk_mono : (k i : ℝ) ≤ (k (i + 1) : ℝ) := by
      dsimp only [k]; push_cast; linarith
    have hm_mono : m i ≤ m (i + 1) := by
      apply Nat.ceil_mono
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) hk_mono hα.le) hc₀.le
    refine ⟨by exact_mod_cast hm_mono, ?_⟩
    have hk_succ_le : (k (i + 1) : ℝ) ≤ 2 * (k i : ℝ) := by
      have hk1 : 1 ≤ k i := hk_ge_one i
      have hnat : k (i + 1) ≤ 2 * k i := by dsimp only [k]; omega
      exact_mod_cast hnat
    have hceil_lt : (m (i + 1) : ℝ) < c₀ * (k (i + 1) : ℝ) ^ α + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg hc₀.le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    have hpow_succ : c₀ * (k (i + 1) : ℝ) ^ α ≤ 2 ^ α * (m i : ℝ) := by
      calc
        c₀ * (k (i + 1) : ℝ) ^ α ≤ c₀ * (2 * (k i : ℝ)) ^ α :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (Nat.cast_nonneg _) hk_succ_le hα.le) hc₀.le
        _ = 2 ^ α * (c₀ * (k i : ℝ) ^ α) := by
          rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)]; ring
        _ ≤ 2 ^ α * (m i : ℝ) :=
          mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Real.rpow_nonneg (by norm_num) _)
    have hmi_ge_one : (1 : ℝ) ≤ (m i : ℝ) := by exact_mod_cast hm_ge_one i
    calc
      (m (i + 1) : ℝ) ≤ c₀ * (k (i + 1) : ℝ) ^ α + 1 := hceil_lt.le
      _ ≤ 2 ^ α * (m i : ℝ) + (m i : ℝ) := by linarith
      _ = C₂ * (m i : ℝ) := by simp [C₂]; ring
  have htend : Filter.Tendsto (fun i ↦ (H i).edges.card) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop]
    intro B
    refine Filter.eventually_atTop.mpr ⟨Nat.ceil ((B : ℝ) / c₀), fun i hi ↦ ?_⟩
    rw [hH_card i]
    have hki_ge_one : (1 : ℝ) ≤ (k i : ℝ) := by exact_mod_cast hk_ge_one i
    have hki_le_pow : (k i : ℝ) ≤ (k i : ℝ) ^ α := by
      simpa using Real.rpow_le_rpow_of_exponent_le hki_ge_one h1_lt_α.le
    have hi_le_ki : (i : ℝ) ≤ (k i : ℝ) := by dsimp only [k]; push_cast; linarith
    have hB_le : (B : ℝ) ≤ (m i : ℝ) := by
      calc
        (B : ℝ) = c₀ * ((B : ℝ) / c₀) := (mul_div_cancel₀ _ (ne_of_gt hc₀)).symm
        _ ≤ c₀ * (Nat.ceil ((B : ℝ) / c₀) : ℝ) :=
          mul_le_mul_of_nonneg_left (Nat.le_ceil _) hc₀.le
        _ ≤ c₀ * (i : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hi) hc₀.le
        _ ≤ c₀ * (k i : ℝ) := mul_le_mul_of_nonneg_left hi_le_ki hc₀.le
        _ ≤ c₀ * (k i : ℝ) ^ α := mul_le_mul_of_nonneg_left hki_le_pow hc₀.le
        _ ≤ (m i : ℝ) := Nat.le_ceil _
    exact_mod_cast hB_le
  obtain ⟨c₁, hc₁, N₁, hres⟩ :=
    condNrd_lower_bound_of_shrinking hsub H hH_nr hC₁ hC₂ hε₀ hε₁
      (fun i ↦ (hH_card i).symm ▸ hm_ge_one i) hshrink hgrowth htend
  have hexp_eq : 1 / (1 - ε) = α / (c : ℝ) := by
    rw [h1mε, one_div_div]
  refine ⟨c₁, hc₁, N₁, fun n hn ↦ ?_⟩
  simpa only [hexp_eq] using hres n hn

/-- If `P | Q` is an `I`-substructure of `R | S` with each `|I j| ≤ c`, `R` is nonempty, `R ⊂ S`,
and `condNrd P Q n ≥ c₀ * n^α` for all sufficiently large `n` (with `0 < c₀`, `0 < α`), then
`condNrd R S n ≥ c₁ * n^(α / c)` for all sufficiently large `n`. (Nonemptiness of `P` and `Q \ P`
follows automatically from the asymptotic lower bound on `condNrd P Q n`.) -/
theorem condNrd_lower_bound_of_substructure {ι₁ ι₂ D₁ D₂ : Type*}
    [Finite ι₁] [Finite ι₂]
    {P Q : Set (ι₁ → D₁)} {R S : Set (ι₂ → D₂)} {I : ι₂ → Finset ι₁}
    (hR : R.Nonempty) (hRS : R ⊂ S)
    (c : ℕ) (hc : ∀ j : ι₂, (I j).card ≤ c)
    (hsub : IsSubstructure P Q R S I)
    {c₀ α : ℝ} (hc₀ : 0 < c₀) (hα : 0 < α)
    (hN₀ : ∃ N₀ : ℕ, ∀ n ≥ N₀, c₀ * (n : ℝ) ^ α ≤ (condNrd P Q n : ℝ)) :
    ∃ c₁ > 0, ∃ N₁ : ℕ, ∀ n ≥ N₁, c₁ * (n : ℝ) ^ (α / (c : ℝ)) ≤ (condNrd R S n : ℝ) := by
  classical
  let _ : Fintype ι₂ := Fintype.ofFinite ι₂
  have hι₂ : Nonempty ι₂ := by
    by_contra hemp
    have : IsEmpty ι₂ := not_nonempty_iff.mp hemp
    obtain ⟨r, hr⟩ := hR
    obtain ⟨s, hsS, hsR⟩ := Set.exists_of_ssubset hRS
    exact hsR (Subsingleton.elim s r ▸ hr)
  rcases Nat.eq_zero_or_pos c with rfl | hc_pos
  · exfalso
    have hle1 := condNrd_le_one_of_forall_eq_empty
      (fun j ↦ Finset.card_eq_zero.mp (Nat.le_zero.mp (hc j))) hsub
    obtain ⟨N₀, hbound⟩ := hN₀
    let x : ℝ := (2 / c₀) ^ (1 / α)
    let n : ℕ := max N₀ (Nat.ceil x + 1)
    have hn_ge : N₀ ≤ n := le_max_left _ _
    have hn_gt_x : x < (n : ℝ) := by
      have h1 : x ≤ (Nat.ceil x : ℝ) := Nat.le_ceil x
      have h2 : (Nat.ceil x + 1 : ℕ) ≤ n := le_max_right _ _
      have h3 : (Nat.ceil x : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h2
      linarith
    have hx_nonneg : 0 ≤ x := Real.rpow_nonneg (div_nonneg (by norm_num) hc₀.le) _
    have hpow_gt : 2 / c₀ < (n : ℝ) ^ α := by
      have hpow := Real.rpow_lt_rpow hx_nonneg hn_gt_x hα
      rwa [← Real.rpow_mul (div_nonneg (by norm_num) hc₀.le),
        one_div_mul_cancel (ne_of_gt hα), Real.rpow_one] at hpow
    have hbig : 2 < c₀ * (n : ℝ) ^ α := (div_lt_iff₀' hc₀).mp hpow_gt
    have hsmall : (condNrd P Q n : ℝ) ≤ 1 := by exact_mod_cast hle1 n
    linarith [hbound n hn_ge]
  · by_cases hαc : α ≤ (c : ℝ)
    · obtain ⟨j₀⟩ := hι₂
      let r₂ : ℕ := Fintype.card ι₂
      have hr₂_pos : 0 < r₂ := Fintype.card_pos_iff.mpr ⟨j₀⟩
      have hr₂_real : (0 : ℝ) < (r₂ : ℝ) := Nat.cast_pos.mpr hr₂_pos
      have hc_real : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc_pos
      refine ⟨1 / (2 * (r₂ : ℝ)), by positivity, r₂, fun n hn ↦ ?_⟩
      have hdiv_ge1 : 1 ≤ n / r₂ := Nat.div_pos hn hr₂_pos
      have hn_lt : n < r₂ * (n / r₂ + 1) := Nat.lt_mul_div_succ n hr₂_pos
      have hn_le_nat : n ≤ 2 * r₂ * (n / r₂) := by
        have hstep : r₂ * (n / r₂ + 1) ≤ r₂ * (2 * (n / r₂)) :=
          Nat.mul_le_mul_left r₂ (by omega)
        linarith
      have hbase_le : (n / r₂ : ℕ) ≤ condNrd R S n :=
        div_card_le_condNrd hR (Set.exists_of_ssubset hRS) n
      have hn_le_cond : (n : ℝ) ≤ (2 * (r₂ : ℝ)) * (condNrd R S n : ℝ) := by
        have h1 : (n : ℝ) ≤ (2 * (r₂ : ℝ)) * ((n / r₂ : ℕ) : ℝ) := by exact_mod_cast hn_le_nat
        have h2 : ((n / r₂ : ℕ) : ℝ) ≤ (condNrd R S n : ℝ) := by exact_mod_cast hbase_le
        exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hr₂_pos.trans_le hn
      have hexp_le_one : α / (c : ℝ) ≤ 1 := (div_le_one hc_real).mpr hαc
      have hpow_le : (n : ℝ) ^ (α / (c : ℝ)) ≤ (n : ℝ) := by
        simpa using Real.rpow_le_rpow_of_exponent_le hn_ge_one hexp_le_one
      calc
        1 / (2 * (r₂ : ℝ)) * (n : ℝ) ^ (α / (c : ℝ))
            ≤ 1 / (2 * (r₂ : ℝ)) * (n : ℝ) :=
              mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ ≤ (condNrd R S n : ℝ) := by
              rw [one_div, inv_mul_le_iff₀ (by positivity)]
              exact hn_le_cond
    · push Not at hαc
      exact condNrd_lower_bound_of_substructure_gt hc_pos hc hsub hc₀ hαc hN₀

end Papers.arxiv_2605_19055
