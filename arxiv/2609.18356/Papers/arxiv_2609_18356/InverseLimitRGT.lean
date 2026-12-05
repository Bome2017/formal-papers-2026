module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Arz, "Pathology-Free Real-Space
   Renormalization Group Theory on an Inverse Limit Space", arXiv:2609.18356 (v1),
   https://arxiv.org/abs/2609.18356. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.Order.MonotoneConvergence
public import Papers.arxiv_2609_18356.FundamentalDomains
public import Papers.arxiv_2609_18356.IsingFiniteGraphs

/-!
# Inverse Limit Space, Physical Subspace, and Continuity of the Limit RGT

This module formalizes the inverse-limit construction and main theorems of Section 2.1 in
Fabio Arz, *Pathology-Free Real-Space Renormalization Group Theory on an Inverse Limit Space*
(`arXiv:2609.18356v1`).

## Main declarations

* `Papers.arxiv_2609_18356.lemma_2_2`: Cauchy completeness criterion from summable consecutive
  differences `∑_{n=1}^∞ ‖a_n - a_{n-1}‖ < ∞` (`Lemma 2.2` / `Lem1`).
* `Papers.arxiv_2609_18356.CoveringRGTTower`: tower of finite connected multigraph coverings
  `(Λ_n)_{n ∈ ℕ}` with compatible block structures, fundamental domain partitions `Q_1^n, …, Q_b^n`,
  and symmetry groups `S_n` (`Section 2`).
* `Papers.arxiv_2609_18356.normProj`, `InverseLimitSpace`, `RGTDomain`, `limitRGT`: normalized
  energy-density projections `ω_{n,m} = b^{-(n-m)} (π_{n,m})_*`, the inverse-limit vector space
  `𝒱_∞`, the convergence domain `𝒟(R)`, and the limit renormalization operator `R`.
* `Papers.arxiv_2609_18356.defect` & `lemma_2_4`: non-commutation defect `ΔH_n` (`Eq3`) and the
  telescoping defect bound `‖ω_{n-1,m} R_n H_n - R_{m+1} H_{m+1}‖_∞ ≤ ∑_{k=m+2}^n b^{-(k-1-m)}
  ‖ΔH_k‖_∞` (`Lemma 2.4` / `Lem4`).
* `Papers.arxiv_2609_18356.PhysicalSubspace`, `theorem_2_5`, `theorem_2_6`: sub-volume-defect
  subspace `𝒱_phys ⊆ 𝒱_∞`, inclusion `𝒱_phys ⊆ 𝒟(R)` (`Theorem 2.5` / `Thm1`), and RGT invariance
  `R(𝒱_phys) ⊆ 𝒱_phys` (`Theorem 2.6` / `Thm2`).
* `Papers.arxiv_2609_18356.energyDensityNorm` & `theorem_2_7`: canonical `NormedAddCommGroup` and
  `NormedSpace ℝ` structure on `𝒱_phys` via `‖H‖ = lim_{n → ∞} ‖H_n‖_∞ / |Λ_n|`, and `b`-Lipschitz
  continuity of `R : 𝒱_phys → 𝒱_phys` (`Theorem 2.7` / `Thm3`).

## Source correspondence

* Section 2 (inverse-limit projections `ω_{n,m}`, `𝒱_∞`, `𝒟(R)`) and Section 2.1 (`Lemma 2.2`,
  `Eq3`, `Lemma 2.4`, `Theorem 2.5`, `Theorem 2.6`, energy-density norm, `Theorem 2.7`) in
  `main.tex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_18356

open Filter Topology Finset BigOperators ProbabilityTheory
open scoped NNReal Graph

section Lemma22

/-- **Lemma 2.2 (`Lem1`)**: in any complete normed additive group (in particular `ℝ^d` and finite
configuration function spaces `SpinConfig V → ℝ`), if `∑_{n=1}^∞ ‖a_n - a_{n-1}‖ < ∞`, then `(a_n)`
converges to a limit `a = lim_{n → ∞} a_n`. -/
theorem lemma_2_2 {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {a : ℕ → E}
    (hsum : Summable fun n : ℕ ↦ ‖a (n + 1) - a n‖) :
    ∃ x : E, Tendsto a atTop (𝓝 x) := by
  have hdist : Summable fun n : ℕ ↦ dist (a n) (a (n + 1)) := by
    refine hsum.congr fun n ↦ ?_
    rw [dist_comm, dist_eq_norm]
  exact cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hdist)

/-- Specialization of **Lemma 2.2 (`Lem1`)** to `ℝ^d` (`Fin d → ℝ`), matching the literal statement
in `main.tex` (lines 542–556). -/
theorem lemma_2_2_euclidean {d : ℕ} {a : ℕ → Fin d → ℝ}
    (hsum : Summable fun n : ℕ ↦ ‖a (n + 1) - a n‖) :
    ∃ x : Fin d → ℝ, Tendsto a atTop (𝓝 x) :=
  lemma_2_2 hsum

end Lemma22

section CoveringRGTTower

/-- A tower of finite connected multigraph coverings `(Λ_n)_{n ∈ ℕ}` of block factor `b > 1`
equipped with compatible block partitions, symmetry actions, and fundamental domain partitions
(`Section 2`, lines 473–612). -/
structure CoveringRGTTower where
  /-- Ambient vertex carrier at level `n`. -/
  Vertex : ℕ → Type*
  /-- Ambient edge carrier at level `n`. -/
  Edge : ℕ → Type*
  /-- Finite connected multigraph `Λ_n` at level `n`. -/
  graph : ∀ n : ℕ, Graph (Vertex n) (Edge n)
  /-- Explicit finiteness of `V(Λ_n)`. -/
  fintypeVertex : ∀ n : ℕ, Fintype V(graph n)
  /-- Decidable equality on `V(Λ_n)`. -/
  decEqVertex : ∀ n : ℕ, DecidableEq V(graph n)
  /-- Explicit finiteness of `E(Λ_n)`. -/
  fintypeEdge : ∀ n : ℕ, Fintype E(graph n)
  /-- Connectedness of each finite multigraph `Λ_n`. -/
  connected : ∀ n : ℕ, (graph n).Connected
  /-- Block coarse-graining factor `b`. -/
  b : ℕ
  /-- `b > 1` (`Section 2`, line 473). -/
  one_lt_b : 1 < b
  /-- Local block-spin transition rule `t` satisfying `R1`–`R3`. -/
  rule : BlockRule b
  /-- Covering projections `π_{n,m} : Λ_n → Λ_m` for `m ≤ n`. -/
  proj : ∀ {n m : ℕ}, m ≤ n → GraphHom (graph n) (graph m)
  /-- Each `π_{n,m}` is a graph covering. -/
  covering_proj : ∀ {n m : ℕ} (h : m ≤ n), GraphCovering (proj h)
  /-- Identity law `π_{n,n} = id`. -/
  proj_refl : ∀ n : ℕ, proj (le_refl n) = GraphHom.id (graph n)
  /-- Functoriality `π_{k,m} ∘ π_{n,k} = π_{n,m}` for `m ≤ k ≤ n`. -/
  proj_comp : ∀ {n k m : ℕ} (hmk : m ≤ k) (hkn : k ≤ n),
    (proj hmk).comp (proj hkn) = proj (hmk.trans hkn)
  /-- Degree of the one-step covering `π_{n+1,n}` is `b` (`Proposition 1.5`). -/
  fiber_card_succ : ∀ (n : ℕ) (x : V(graph n)),
    Nat.card {u : V(graph (n + 1)) // (proj (Nat.le_succ n)).toVertex u = x} = b
  /-- Block decomposition `V(Λ_n) × Fin b ≃ V(Λ_{n+1})` at step `n + 1` (`φ_{n+1}^{-1}(x)`). -/
  block : ∀ n : ℕ, V(graph n) × Fin b ≃ V(graph (n + 1))
  /-- Fundamental domain subgraphs `Q_0^{n+1}, …, Q_{b-1}^{n+1}` of `π_{n+1,n} : Λ_{n+1} → Λ_n`. -/
  fundDom : ∀ n : ℕ, Fin b → Graph (Vertex (n + 1)) (Edge (n + 1))
  /-- `Q_0^{n+1}, …, Q_{b-1}^{n+1}` form a fundamental domain partition of `Λ_{n+1}`. -/
  fundDomPartition : ∀ n : ℕ,
    FundamentalDomainPartition (proj (Nat.le_succ n)) b (fundDom n)
  /-- Block-fundamental-domain alignment (`Section 2.1`, lines 581–582 & 603–607): for each piece
  `i : Fin b` and coarse block center `x ∈ V(Λ_n)`, the `i`-th fundamental domain lift of the block
  `block_n(x, ·)` at level `n + 2` is the block over the `i`-th fundamental domain lift of `x` at
  level `n + 1`, up to a spatial block symmetry in `rule.blockSym`. -/
  block_piece_compat : ∀ (n : ℕ) (i : Fin b) (x : V(graph n)),
    ∃ perm ∈ rule.blockSym, ∀ j : Fin b,
      (fundDomPartition (n + 1)).pieceVertexEquiv (i, block n (x, j)) =
        block (n + 1) ((fundDomPartition n).pieceVertexEquiv (i, x), perm j)
  /-- Symmetry group `S_n` acting on `Ω_{Λ_n}` (`Section 2`, line 490). -/
  Sym : ℕ → Type*
  /-- Group structure on `S_n`. -/
  symGroup : ∀ n : ℕ, Group (Sym n)
  /-- Symmetry action on `SpinConfig V(Λ_n)`. -/
  symAction : ∀ n : ℕ, @MulAction (Sym n) (SpinConfig V(graph n)) (symGroup n).toMonoid
  /-- Pullback along `π_{n,m}` preserves `S`-invariance (`(π_{n,m})_* : 𝒱_n → 𝒱_m`). -/
  pullback_invariant : ∀ {n m : ℕ} (h : m ≤ n) (H : SpinConfig V(graph n) → ℝ),
    (∀ (s : Sym n) (σ : SpinConfig V(graph n)),
      H (@SMul.smul _ _ (symAction n).toSMul s σ) = H σ) →
    ∀ (s : Sym m) (σ : SpinConfig V(graph m)),
      H (σ ∘ (proj h).toVertex) = H ((@SMul.smul _ _ (symAction m).toSMul s σ) ∘ (proj h).toVertex)
  /-- Finite-volume RGT `R_{n+1}` maps `S_{n+1}`-invariant Hamiltonians to `S_n`-invariant
  Hamiltonians (`R_{n+1} : 𝒱_{n+1} → 𝒱_n`, line 492). -/
  rgt_invariant : ∀ (n : ℕ) (H : SpinConfig V(graph (n + 1)) → ℝ),
    (∀ (s : Sym (n + 1)) (σ : SpinConfig V(graph (n + 1))),
      H (@SMul.smul _ _ (symAction (n + 1)).toSMul s σ) = H σ) →
    ∀ (s : Sym n) (σ : SpinConfig V(graph n)),
      @finiteRGT _ _ (fintypeVertex n) (fintypeVertex (n + 1)) (decEqVertex (n + 1)) b
        rule (block n) H (@SMul.smul _ _ (symAction n).toSMul s σ) =
      @finiteRGT _ _ (fintypeVertex n) (fintypeVertex (n + 1)) (decEqVertex (n + 1)) b
        rule (block n) H σ

namespace CoveringRGTTower

variable (T : CoveringRGTTower)

attribute [local instance] CoveringRGTTower.fintypeVertex
attribute [local instance] CoveringRGTTower.decEqVertex
attribute [local instance] CoveringRGTTower.fintypeEdge
attribute [local instance] CoveringRGTTower.symGroup
attribute [local instance] CoveringRGTTower.symAction

/-- Shorthand for the vertex type `V(Λ_n)` at level `n`. -/
abbrev VAt (n : ℕ) : Type _ := V(T.graph n)

/-- Number of vertices `|Λ_n|` at level `n`. -/
def vol (n : ℕ) : ℕ := Fintype.card (T.VAt n)

theorem vol_def (n : ℕ) : T.vol n = Fintype.card (T.VAt n) := rfl

theorem b_pos : 0 < T.b := Nat.zero_lt_of_lt T.one_lt_b

theorem b_cast_pos : (0 : ℝ) < (T.b : ℝ) := Nat.cast_pos.mpr T.b_pos

theorem one_lt_b_cast : (1 : ℝ) < (T.b : ℝ) := Nat.one_lt_cast.mpr T.one_lt_b

theorem b_cast_ne_zero : (T.b : ℝ) ≠ 0 := T.b_cast_pos.ne'

theorem vol_pos (n : ℕ) : 0 < T.vol n := by
  obtain ⟨x, hx⟩ := (T.connected n).nonempty
  have : Nonempty (T.VAt n) := ⟨⟨x, hx⟩⟩
  exact Fintype.card_pos

theorem vol_cast_pos (n : ℕ) : (0 : ℝ) < (T.vol n : ℝ) :=
  Nat.cast_pos.mpr (T.vol_pos n)

theorem vol_cast_ne_zero (n : ℕ) : (T.vol n : ℝ) ≠ 0 :=
  (T.vol_cast_pos n).ne'

theorem vol_succ (n : ℕ) : T.vol (n + 1) = T.b * T.vol n := by
  dsimp [vol, VAt]
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  exact card_vertexSet_eq_mul_of_covering (T.fiber_card_succ n)

theorem vol_eq_pow_mul_vol_zero (n : ℕ) : T.vol n = T.b ^ n * T.vol 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [T.vol_succ n, ih, pow_succ']
    ring

theorem vol_cast_eq_pow_mul (n : ℕ) : (T.vol n : ℝ) = (T.b : ℝ) ^ n * (T.vol 0 : ℝ) := by
  rw [T.vol_eq_pow_mul_vol_zero n]
  push_cast
  rfl

/-- Since `1 < b` and `Λ_{n+1}` is connected, every fundamental domain piece `Q_i^{n+1}` has a
nonempty vertex boundary `∂Q_i^{n+1}` in `Λ_{n+1}`, ensuring `setDist` to `∂Q_i^{n+1}` is never
evaluated on the empty set. -/
theorem vertexBoundary_fundDom_nonempty (n : ℕ) (i : Fin T.b) :
    (vertexBoundary (T.fundDom n i) (T.graph (n + 1))).Nonempty := by
  have hb : 1 < T.b := T.one_lt_b
  let j : Fin T.b := ⟨(i.1 + 1) % T.b, Nat.mod_lt _ T.b_pos⟩
  have hij : j ≠ i := by
    intro h
    have hval : (i.1 + 1) % T.b = i.1 := congrArg Fin.val h
    have hilt : i.1 < T.b := i.2
    by_cases h1 : i.1 + 1 < T.b
    · rw [Nat.mod_eq_of_lt h1] at hval; omega
    · have heq : i.1 + 1 = T.b := by omega
      rw [heq, Nat.mod_self] at hval; omega
  obtain ⟨x₀, hx₀⟩ := (T.connected n).nonempty
  let u := (T.fundDomPartition n).pieceVertexEquiv (i, ⟨x₀, hx₀⟩)
  let w := (T.fundDomPartition n).pieceVertexEquiv (j, ⟨x₀, hx₀⟩)
  have hu_mem : u.1 ∈ V(T.fundDom n i) := by
    dsimp [u]
    rw [FundamentalDomainPartition.pieceVertexEquiv_apply]
    exact ((T.fundDomPartition n).isFundamentalDomain i |>.vertexEquiv.symm ⟨x₀, hx₀⟩).2
  have hw_mem_j : w.1 ∈ V(T.fundDom n j) := by
    dsimp [w]
    rw [FundamentalDomainPartition.pieceVertexEquiv_apply]
    exact ((T.fundDomPartition n).isFundamentalDomain j |>.vertexEquiv.symm ⟨x₀, hx₀⟩).2
  have hw_not_i : w.1 ∉ V(T.fundDom n i) :=
    Set.disjoint_left.mp ((T.fundDomPartition n).pairwise_disjoint hij) hw_mem_j
  obtain ⟨_, ⟨p⟩⟩ := Graph.reachable_def.mp ((T.connected (n + 1)).reachable u.2 w.2)
  obtain ⟨z, hz, _, _⟩ := walk_exists_vertexBoundary_lt_length hu_mem w.2 hw_not_i p
  exact ⟨z, hz⟩

/-- Space `𝒱_n = ℱ(Ω_{Λ_n} / S_n)` of `S_n`-invariant Hamilton functions at level `n`
(`Section 2`, line 490). -/
abbrev LevelSpace (n : ℕ) : Submodule ℝ (SpinConfig (T.VAt n) → ℝ) :=
  InvariantHamiltonian (T.Sym n) (T.VAt n)

/-- Configuration pullback `(π_{n,m}^* σ)_x = σ_{π_{n,m}(x)}` (`Section 2`, line 502). -/
def pullbackConfig {n m : ℕ} (h : m ≤ n) (σ : SpinConfig (T.VAt m)) : SpinConfig (T.VAt n) :=
  fun x ↦ σ ((T.proj h).toVertex x)

theorem pullbackConfig_def {n m : ℕ} (h : m ≤ n) (σ : SpinConfig (T.VAt m)) :
    T.pullbackConfig h σ = fun x ↦ σ ((T.proj h).toVertex x) := rfl

@[simp]
theorem pullbackConfig_apply {n m : ℕ} (h : m ≤ n) (σ : SpinConfig (T.VAt m)) (x : T.VAt n) :
    T.pullbackConfig h σ x = σ ((T.proj h).toVertex x) := rfl

@[simp]
theorem pullbackConfig_refl (n : ℕ) (σ : SpinConfig (T.VAt n)) :
    T.pullbackConfig (le_refl n) σ = σ := by
  ext x
  simp [pullbackConfig, T.proj_refl n]

theorem pullbackConfig_comp {n k m : ℕ} (hmk : m ≤ k) (hkn : k ≤ n) (σ : SpinConfig (T.VAt m)) :
    T.pullbackConfig hkn (T.pullbackConfig hmk σ) = T.pullbackConfig (hmk.trans hkn) σ := by
  ext x
  simp [pullbackConfig, ← T.proj_comp hmk hkn]

/-- Unnormalized pushforward `(π_{n,m})_* v_n (σ) = v_n(π_{n,m}^* σ)` (`Section 2`, eq. 500). -/
def pushforwardFun {n m : ℕ} (h : m ≤ n) (v : SpinConfig (T.VAt n) → ℝ) :
    SpinConfig (T.VAt m) → ℝ :=
  fun σ ↦ v (T.pullbackConfig h σ)

theorem pushforwardFun_def {n m : ℕ} (h : m ≤ n) (v : SpinConfig (T.VAt n) → ℝ) :
    T.pushforwardFun h v = fun σ ↦ v (T.pullbackConfig h σ) := rfl

@[simp]
theorem pushforwardFun_apply {n m : ℕ} (h : m ≤ n) (v : SpinConfig (T.VAt n) → ℝ)
    (σ : SpinConfig (T.VAt m)) :
    T.pushforwardFun h v σ = v (T.pullbackConfig h σ) := rfl

/-- Normalized energy-density projection `ω_{n,m} = b^{-(n-m)} (π_{n,m})_*` (`Section 2`,
eq. 504). -/
noncomputable def normProj {n m : ℕ} (h : m ≤ n) (v : SpinConfig (T.VAt n) → ℝ) :
    SpinConfig (T.VAt m) → ℝ :=
  fun σ ↦ ((T.b : ℝ) ^ (n - m))⁻¹ * v (T.pullbackConfig h σ)

theorem normProj_def {n m : ℕ} (h : m ≤ n) (v : SpinConfig (T.VAt n) → ℝ) :
    T.normProj h v = fun σ ↦ ((T.b : ℝ) ^ (n - m))⁻¹ * v (T.pullbackConfig h σ) := rfl

theorem normProj_apply {n m : ℕ} (h : m ≤ n) (v : SpinConfig (T.VAt n) → ℝ)
    (σ : SpinConfig (T.VAt m)) :
    T.normProj h v σ = ((T.b : ℝ) ^ (n - m))⁻¹ * v (T.pullbackConfig h σ) := rfl

@[simp]
theorem normProj_refl (n : ℕ) (v : SpinConfig (T.VAt n) → ℝ) :
    T.normProj (le_refl n) v = v := by
  ext σ
  simp [normProj]

theorem normProj_comp {n k m : ℕ} (hmk : m ≤ k) (hkn : k ≤ n) (v : SpinConfig (T.VAt n) → ℝ) :
    T.normProj hmk (T.normProj hkn v) = T.normProj (hmk.trans hkn) v := by
  ext σ
  simp only [normProj, T.pullbackConfig_comp hmk hkn]
  have hexp : (k - m) + (n - k) = n - m := by omega
  rw [← mul_assoc, ← mul_inv, ← pow_add, hexp]

theorem normProj_add {n m : ℕ} (h : m ≤ n) (u v : SpinConfig (T.VAt n) → ℝ) :
    T.normProj h (u + v) = T.normProj h u + T.normProj h v := by
  ext σ
  simp [normProj, mul_add]

theorem normProj_sub {n m : ℕ} (h : m ≤ n) (u v : SpinConfig (T.VAt n) → ℝ) :
    T.normProj h (u - v) = T.normProj h u - T.normProj h v := by
  ext σ
  simp [normProj, mul_sub]

theorem normProj_smul {n m : ℕ} (h : m ≤ n) (c : ℝ) (v : SpinConfig (T.VAt n) → ℝ) :
    T.normProj h (c • v) = c • T.normProj h v := by
  ext σ
  simp only [normProj, Pi.smul_apply, smul_eq_mul]
  ring

theorem normProj_mem_levelSpace {n m : ℕ} (h : m ≤ n) {v : SpinConfig (T.VAt n) → ℝ}
    (hv : v ∈ T.LevelSpace n) : T.normProj h v ∈ T.LevelSpace m := by
  intro s σ
  simp only [normProj]
  congr 1
  exact (T.pullback_invariant h v hv s σ).symm

theorem configSupNorm_normProj_le {n m : ℕ} (h : m ≤ n) (v : SpinConfig (T.VAt n) → ℝ) :
    configSupNorm (T.normProj h v) ≤ ((T.b : ℝ) ^ (n - m))⁻¹ * configSupNorm v := by
  have hpos : 0 ≤ ((T.b : ℝ) ^ (n - m))⁻¹ := inv_nonneg.mpr (pow_nonneg T.b_cast_pos.le _)
  have heq : T.normProj h v = (((T.b : ℝ) ^ (n - m))⁻¹) • (fun σ ↦ v (T.pullbackConfig h σ)) := rfl
  rw [heq, configSupNorm_smul, abs_of_nonneg hpos]
  exact mul_le_mul_of_nonneg_left
    (configSupNorm_pullback_le (T.proj h).toVertex v) hpos

/-- Continuous linear map `ω_{n,m}` on configuration functions, used to commute `ω_{n,m}` with
limits (`Section 2`, eq. 516). -/
noncomputable def normProjCLM {n m : ℕ} (h : m ≤ n) :
    (SpinConfig (T.VAt n) → ℝ) →L[ℝ] (SpinConfig (T.VAt m) → ℝ) :=
  LinearMap.mkContinuous
    { toFun := T.normProj h
      map_add' := T.normProj_add h
      map_smul' := T.normProj_smul h }
    (((T.b : ℝ) ^ (n - m))⁻¹)
    fun v ↦ by
      rw [← configSupNorm_eq_norm, ← configSupNorm_eq_norm]
      exact T.configSupNorm_normProj_le h v

theorem continuous_normProj {n m : ℕ} (h : m ≤ n) :
    Continuous (T.normProj h) :=
  (T.normProjCLM h).continuous

/-- Finite-volume RGT `R_{n+1} : (Ω_{Λ_{n+1}} → ℝ) → (Ω_{Λ_n} → ℝ)` at step `n + 1`
(`Section 2`, eq. 492). -/
noncomputable def levelRGT (n : ℕ) (H : SpinConfig (T.VAt (n + 1)) → ℝ) :
    SpinConfig (T.VAt n) → ℝ :=
  finiteRGT T.rule (T.block n) H

theorem levelRGT_def (n : ℕ) (H : SpinConfig (T.VAt (n + 1)) → ℝ) :
    T.levelRGT n H = finiteRGT T.rule (T.block n) H := rfl

@[simp]
theorem levelRGT_apply (n : ℕ) (H : SpinConfig (T.VAt (n + 1)) → ℝ) (σ : SpinConfig (T.VAt n)) :
    T.levelRGT n H σ = finiteRGT T.rule (T.block n) H σ := rfl

theorem levelRGT_mem_levelSpace (n : ℕ) {H : SpinConfig (T.VAt (n + 1)) → ℝ}
    (hH : H ∈ T.LevelSpace (n + 1)) : T.levelRGT n H ∈ T.LevelSpace n :=
  T.rgt_invariant n H hH

theorem levelRGT_lipschitz (n : ℕ) :
    LipschitzWith 1 (T.levelRGT n) := by
  refine LipschitzWith.of_dist_le_mul fun G H ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
    ← configSupNorm_eq_norm, ← configSupNorm_eq_norm]
  exact lemma_2_3 T.rule (T.block n) G H

theorem continuous_levelRGT (n : ℕ) : Continuous (T.levelRGT n) :=
  (T.levelRGT_lipschitz n).continuous

/-- Notice that the paper's `ω_{k,m} v_k = v_m ∀ k, m` (eq. 508) holds for `m ≤ k` (`k ≥ m`),
since `π_{k,m} : Λ_k → Λ_m` is defined for `k ≥ m`. Thus the inverse limit space `𝒱_∞` consists of
sequences `v = (v_n)_{n ∈ ℕ}` with `v_n ∈ 𝒱_n` and `ω_{n,m} v_n = v_m` for all `m ≤ n`. -/
structure InverseLimitSpace where
  /-- Component Hamilton function `v_n : Ω_{Λ_n} → ℝ` at level `n`. -/
  level : ∀ n : ℕ, SpinConfig (T.VAt n) → ℝ
  /-- Symmetry invariance `v_n ∈ 𝒱_n`. -/
  mem_level : ∀ n : ℕ, level n ∈ T.LevelSpace n
  /-- Inverse-limit compatibility `ω_{n,m} v_n = v_m` for `m ≤ n`. -/
  proj_compat : ∀ {n m : ℕ} (h : m ≤ n), T.normProj h (level n) = level m

namespace InverseLimitSpace

@[ext]
theorem ext {u v : T.InverseLimitSpace} (h : ∀ n, u.level n = v.level n) : u = v := by
  cases u; cases v; congr; exact funext h

instance instZero : Zero T.InverseLimitSpace where
  zero :=
    { level := fun _ ↦ 0
      mem_level := fun n ↦ (T.LevelSpace n).zero_mem
      proj_compat := fun _ ↦ by ext σ; simp [normProj] }

instance instAdd : Add T.InverseLimitSpace where
  add u v :=
    { level := fun n ↦ u.level n + v.level n
      mem_level := fun n ↦ (T.LevelSpace n).add_mem (u.mem_level n) (v.mem_level n)
      proj_compat := fun h ↦ by rw [T.normProj_add h, u.proj_compat h, v.proj_compat h] }

instance instNeg : Neg T.InverseLimitSpace where
  neg u :=
    { level := fun n ↦ -u.level n
      mem_level := fun n ↦ (T.LevelSpace n).neg_mem (u.mem_level n)
      proj_compat := fun {n m} h ↦ by
        have hneg : -u.level n = (-1 : ℝ) • u.level n := by ext σ; simp
        rw [hneg, T.normProj_smul h, u.proj_compat h]
        ext σ; simp }

instance instSub : Sub T.InverseLimitSpace where
  sub u v :=
    { level := fun n ↦ u.level n - v.level n
      mem_level := fun n ↦ (T.LevelSpace n).sub_mem (u.mem_level n) (v.mem_level n)
      proj_compat := fun h ↦ by rw [T.normProj_sub h, u.proj_compat h, v.proj_compat h] }

instance instSMul : SMul ℝ T.InverseLimitSpace where
  smul c u :=
    { level := fun n ↦ c • u.level n
      mem_level := fun n ↦ (T.LevelSpace n).smul_mem c (u.mem_level n)
      proj_compat := fun h ↦ by rw [T.normProj_smul h, u.proj_compat h] }

@[simp] theorem zero_level (n : ℕ) : (0 : T.InverseLimitSpace).level n = 0 := rfl
@[simp] theorem add_level (u v : T.InverseLimitSpace) (n : ℕ) :
    (u + v).level n = u.level n + v.level n := rfl
@[simp] theorem neg_level (u : T.InverseLimitSpace) (n : ℕ) :
    (-u).level n = -u.level n := rfl
@[simp] theorem sub_level (u v : T.InverseLimitSpace) (n : ℕ) :
    (u - v).level n = u.level n - v.level n := rfl
@[simp] theorem smul_level (c : ℝ) (u : T.InverseLimitSpace) (n : ℕ) :
    (c • u).level n = c • u.level n := rfl

instance instAddCommGroup : AddCommGroup T.InverseLimitSpace where
  add_assoc u v w := by ext n; exact add_assoc _ _ _
  zero_add u := by ext n; exact zero_add _
  add_zero u := by ext n; exact add_zero _
  neg_add_cancel u := by ext n; exact neg_add_cancel _
  add_comm u v := by ext n; exact add_comm _ _
  sub_eq_add_neg u v := by ext n; exact sub_eq_add_neg _ _
  nsmul := nsmulRec
  zsmul := zsmulRec

instance instModule : Module ℝ T.InverseLimitSpace where
  one_smul u := by ext n; exact one_smul ℝ _
  mul_smul a b u := by ext n; exact mul_smul a b _
  smul_zero a := by ext n; exact smul_zero a
  smul_add a u v := by ext n; exact smul_add a _ _
  add_smul a b u := by ext n; exact add_smul a b _
  zero_smul u := by ext n; exact zero_smul ℝ _

end InverseLimitSpace

/-- Approximant sequence `n ↦ ω_{m+n, m}(R_{m+n+1} v_{m+n+1})` for `(R v)_m` (`Section 2`,
eq. 512, indexed by `d = n - 1 - m ≥ 0` so every term has `m ≤ m + d`). -/
noncomputable def rgtApproxSeq (v : T.InverseLimitSpace) (m d : ℕ) :
    SpinConfig (T.VAt m) → ℝ :=
  T.normProj (Nat.le_add_right m d) (T.levelRGT (m + d) (v.level (m + d + 1)))

theorem rgtApproxSeq_def (v : T.InverseLimitSpace) (m d : ℕ) :
    T.rgtApproxSeq v m d =
      T.normProj (Nat.le_add_right m d) (T.levelRGT (m + d) (v.level (m + d + 1))) := rfl

@[simp]
theorem rgtApproxSeq_zero (v : T.InverseLimitSpace) (m : ℕ) :
    T.rgtApproxSeq v m 0 = T.levelRGT m (v.level (m + 1)) := by
  dsimp [rgtApproxSeq]
  exact T.normProj_refl m _

/-- Domain `𝒟(R) ⊆ 𝒱_∞` of points `v ∈ 𝒱_∞` for which `lim_{n → ∞} ω_{n-1,m} R_n v_n` exists in
`𝒱_m` for every `m ∈ ℕ` (`Section 2`, eq. 520). -/
def RGTDomain : Set T.InverseLimitSpace :=
  {v | ∀ m : ℕ, ∃ w : SpinConfig (T.VAt m) → ℝ, Tendsto (T.rgtApproxSeq v m) atTop (𝓝 w)}

theorem rgtApproxSeq_mem_levelSpace (v : T.InverseLimitSpace) (m d : ℕ) :
    T.rgtApproxSeq v m d ∈ T.LevelSpace m :=
  T.normProj_mem_levelSpace _ (T.levelRGT_mem_levelSpace _ (v.mem_level _))

/-- If `v ∈ 𝒟(R)` has levelwise limits `w_m = lim_{d → ∞} ω_{m+d,m} R_{m+d+1} v_{m+d+1}`, then
`w` again belongs to `𝒱_∞` (`Section 2`, eq. 516). -/
theorem mem_inverseLimit_of_tendsto_rgtApprox {v : T.InverseLimitSpace}
    {w : ∀ m : ℕ, SpinConfig (T.VAt m) → ℝ}
    (hw : ∀ m : ℕ, Tendsto (T.rgtApproxSeq v m) atTop (𝓝 (w m))) :
    ∃ W : T.InverseLimitSpace, ∀ m : ℕ, W.level m = w m := by
  refine ⟨{
    level := w
    mem_level := fun m s σ ↦ by
      have hseq : ∀ d : ℕ, T.rgtApproxSeq v m d (s • σ) = T.rgtApproxSeq v m d σ :=
        fun d ↦ T.rgtApproxSeq_mem_levelSpace v m d s σ
      have ht₁ : Tendsto (fun d : ℕ ↦ T.rgtApproxSeq v m d σ) atTop (𝓝 (w m (s • σ))) := by
        have hcomp := (continuous_apply (s • σ)).continuousAt.tendsto.comp (hw m)
        exact hcomp.congr fun d ↦ hseq d
      have ht₂ := (continuous_apply σ).continuousAt.tendsto.comp (hw m)
      exact tendsto_nhds_unique ht₁ ht₂
    proj_compat := fun {k m} hmk ↦ by
      have ht₁ : Tendsto (fun d : ℕ ↦ T.normProj hmk (T.rgtApproxSeq v k d))
          atTop (𝓝 (T.normProj hmk (w k))) :=
        (T.continuous_normProj hmk).continuousAt.tendsto.comp (hw k)
      have hshift : ∀ n₁ n₂ : ℕ, n₁ = n₂ → ∀ (h₁ : m ≤ n₁) (h₂ : m ≤ n₂),
          T.normProj h₁ (T.levelRGT n₁ (v.level (n₁ + 1))) =
            T.normProj h₂ (T.levelRGT n₂ (v.level (n₂ + 1))) := by
        rintro n₁ _ rfl h₁ h₂
        rfl
      have heq : (fun d : ℕ ↦ T.normProj hmk (T.rgtApproxSeq v k d)) =
          fun d : ℕ ↦ T.rgtApproxSeq v m ((k - m) + d) := by
        ext d σ
        dsimp [rgtApproxSeq]
        rw [T.normProj_comp]
        exact congrFun
          (hshift (k + d) (m + (k - m + d)) (by omega) _ _) σ
      rw [heq] at ht₁
      have ht₂ : Tendsto (fun d : ℕ ↦ T.rgtApproxSeq v m ((k - m) + d)) atTop (𝓝 (w m)) := by
        simpa [add_comm] using (tendsto_add_atTop_iff_nat (k - m)).mpr (hw m)
      exact tendsto_nhds_unique ht₁ ht₂
  }, fun _ ↦ rfl⟩

/-- The inverse-limit RGT `R : 𝒟(R) → 𝒱_∞` defined by `(R v)_m = lim_{n → ∞} ω_{n-1,m} R_n v_n`
(`Section 2`, lines 512–520). -/
noncomputable def limitRGTOnDomain (v : T.InverseLimitSpace) (hv : v ∈ T.RGTDomain) :
    T.InverseLimitSpace :=
  (T.mem_inverseLimit_of_tendsto_rgtApprox (fun m ↦ Classical.choose_spec (hv m))).choose

theorem tendsto_rgtApproxSeq_limitRGTOnDomain (v : T.InverseLimitSpace) (hv : v ∈ T.RGTDomain)
    (m : ℕ) :
    Tendsto (T.rgtApproxSeq v m) atTop (𝓝 ((T.limitRGTOnDomain v hv).level m)) := by
  have hspec := (T.mem_inverseLimit_of_tendsto_rgtApprox
    (fun k ↦ Classical.choose_spec (hv k))).choose_spec m
  rw [limitRGTOnDomain, hspec]
  exact Classical.choose_spec (hv m)

/-! ### Defect `ΔH_n` (`Eq3`) and Lemma 2.4 (`Lem4`) -/

/-- Restriction `σ_{Q_i^{n+1}} ∈ Ω_{Λ_n}` of a fine configuration `σ ∈ Ω_{Λ_{n+1}}` to the `i`-th
fundamental domain `Q_i^{n+1}` (`Section 2.1`, eq. 587). -/
noncomputable def restrictToPiece (n : ℕ) (i : Fin T.b)
    (σ : SpinConfig (T.VAt (n + 1))) : SpinConfig (T.VAt n) :=
  fun x ↦ σ ((T.fundDomPartition n).pieceVertexEquiv (i, x))

theorem restrictToPiece_def (n : ℕ) (i : Fin T.b) (σ : SpinConfig (T.VAt (n + 1))) :
    T.restrictToPiece n i σ = fun x ↦ σ ((T.fundDomPartition n).pieceVertexEquiv (i, x)) := rfl

@[simp]
theorem restrictToPiece_apply (n : ℕ) (i : Fin T.b) (σ : SpinConfig (T.VAt (n + 1)))
    (x : T.VAt n) :
    T.restrictToPiece n i σ x = σ ((T.fundDomPartition n).pieceVertexEquiv (i, x)) := rfl

@[simp]
theorem restrictToPiece_pullbackConfig (n : ℕ) (i : Fin T.b) (σ : SpinConfig (T.VAt n)) :
    T.restrictToPiece n i (T.pullbackConfig (Nat.le_succ n) σ) = σ := by
  ext x
  simp [restrictToPiece, pullbackConfig]

/-- Sum of fundamental-domain restrictions `H_{n+1}^Q(s) := ∑_{i=1}^b H_n(s_{Q_i^{n+1}})`
(`Section 2.1`, line 612). -/
noncomputable def pieceSumHamiltonian (n : ℕ) (H : SpinConfig (T.VAt n) → ℝ) :
    SpinConfig (T.VAt (n + 1)) → ℝ :=
  fun s ↦ ∑ i : Fin T.b, H (T.restrictToPiece n i s)

theorem pieceSumHamiltonian_def (n : ℕ) (H : SpinConfig (T.VAt n) → ℝ) :
    T.pieceSumHamiltonian n H = fun s ↦ ∑ i : Fin T.b, H (T.restrictToPiece n i s) := rfl

@[simp]
theorem pieceSumHamiltonian_apply (n : ℕ) (H : SpinConfig (T.VAt n) → ℝ)
    (s : SpinConfig (T.VAt (n + 1))) :
    T.pieceSumHamiltonian n H s = ∑ i : Fin T.b, H (T.restrictToPiece n i s) := rfl

/-- Non-commutation defect `ΔH_{n+1}(σ) := H_{n+1}(σ) - ∑_{i=1}^b H_n(σ_{Q_i^{n+1}})` at level
`n + 1` (`Section 2.1`, `Eq3`, eq. 583; indexed so `T.defect v n` represents `Δv_{n+1}`). -/
noncomputable def defect (v : T.InverseLimitSpace) (n : ℕ) :
    SpinConfig (T.VAt (n + 1)) → ℝ :=
  fun σ ↦ v.level (n + 1) σ - T.pieceSumHamiltonian n (v.level n) σ

theorem defect_def (v : T.InverseLimitSpace) (n : ℕ) :
    T.defect v n = fun σ ↦ v.level (n + 1) σ - T.pieceSumHamiltonian n (v.level n) σ := rfl

theorem defect_apply (v : T.InverseLimitSpace) (n : ℕ) (σ : SpinConfig (T.VAt (n + 1))) :
    T.defect v n σ = v.level (n + 1) σ - T.pieceSumHamiltonian n (v.level n) σ := rfl

theorem level_succ_eq_pieceSum_add_defect (v : T.InverseLimitSpace) (n : ℕ)
    (σ : SpinConfig (T.VAt (n + 1))) :
    v.level (n + 1) σ = T.pieceSumHamiltonian n (v.level n) σ + T.defect v n σ := by
  simp [defect]

/-- Exact commutation of `ω_{n+1,n} ∘ R_{n+2}` on decoupled piece-sum Hamiltonians `H_{n+2}^Q`
(`Section 2.1`, lines 603–612):
`ω_{n+1,n}(R_{n+2} H_{n+2}^Q)(σ) = R_{n+1} H_{n+1}(σ)`. -/
theorem normProj_levelRGT_pieceSum (n : ℕ) (H : SpinConfig (T.VAt (n + 1)) → ℝ)
    (σ : SpinConfig (T.VAt n)) :
    T.normProj (Nat.le_succ n) (T.levelRGT (n + 1) (T.pieceSumHamiltonian (n + 1) H)) σ =
      T.levelRGT n H σ := by
  let τ : SpinConfig (T.VAt (n + 1)) := T.pullbackConfig (Nat.le_succ n) σ
  let ePiece : SpinConfig (T.VAt (n + 2)) ≃ (Fin T.b → SpinConfig (T.VAt (n + 1))) :=
    { toFun := fun s i x ↦ T.restrictToPiece (n + 1) i s x
      invFun := fun f v ↦
        let p := (T.fundDomPartition (n + 1)).pieceVertexEquiv.symm v
        f p.1 p.2
      left_inv := fun s ↦ by
        ext v
        simp [restrictToPiece]
      right_inv := fun f ↦ by
        ext i x
        simp [restrictToPiece] }
  have hker : ∀ s : SpinConfig (T.VAt (n + 2)),
      finiteVolumeKernel T.rule (T.block (n + 1)) τ s =
        ∏ i : Fin T.b, finiteVolumeKernel T.rule (T.block n)
          (T.restrictToPiece n i τ) (ePiece s i) := by
    intro s
    rw [finiteVolumeKernel_apply, ← Equiv.prod_comp (T.fundDomPartition n).pieceVertexEquiv]
    rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun x _ ↦ ?_
    obtain ⟨perm, hperm_mem, hperm⟩ := T.block_piece_compat n i x
    have hfun : (fun j : Fin T.b ↦
        s (T.block (n + 1) ((T.fundDomPartition n).pieceVertexEquiv (i, x), j))) =
        (fun j : Fin T.b ↦ ePiece s i (T.block n (x, perm.symm j))) := by
      ext j
      have hp := hperm (perm.symm j)
      simp only [Equiv.apply_symm_apply] at hp
      change s (T.block (n + 1) ((T.fundDomPartition n).pieceVertexEquiv (i, x), j)) =
        s ((T.fundDomPartition (n + 1)).pieceVertexEquiv (i, T.block n (x, perm.symm j)))
      rw [hp]
    rw [hfun]
    have hcomp : (fun j : Fin T.b ↦ ePiece s i (T.block n (x, perm.symm j))) =
        (fun j : Fin T.b ↦ ePiece s i (T.block n (x, j))) ∘ ⇑perm⁻¹ := rfl
    rw [hcomp, T.rule.perm_symm (T.rule.blockSym.inv_mem hperm_mem)]
    rfl
  have hprod_sum :
      (∑ s : SpinConfig (T.VAt (n + 2)),
        finiteVolumeKernel T.rule (T.block (n + 1)) τ s *
          Real.exp (-T.pieceSumHamiltonian (n + 1) H s)) =
      ∏ i : Fin T.b, ∑ u : SpinConfig (T.VAt (n + 1)),
        finiteVolumeKernel T.rule (T.block n) (T.restrictToPiece n i τ) u *
          Real.exp (-H u) := by
    rw [← Equiv.sum_comp ePiece.symm]
    have hterm : ∀ f : Fin T.b → SpinConfig (T.VAt (n + 1)),
        finiteVolumeKernel T.rule (T.block (n + 1)) τ (ePiece.symm f) *
          Real.exp (-T.pieceSumHamiltonian (n + 1) H (ePiece.symm f)) =
        ∏ i : Fin T.b,
          (finiteVolumeKernel T.rule (T.block n) (T.restrictToPiece n i τ) (f i) *
            Real.exp (-H (f i))) := by
      intro f
      rw [hker (ePiece.symm f), Equiv.apply_symm_apply]
      have hHsum : T.pieceSumHamiltonian (n + 1) H (ePiece.symm f) = ∑ i : Fin T.b, H (f i) := by
        dsimp [pieceSumHamiltonian]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change H (ePiece (ePiece.symm f) i) = H (f i)
        rw [Equiv.apply_symm_apply]
      rw [hHsum, ← Finset.sum_neg_distrib, Real.exp_sum, ← Finset.prod_mul_distrib]
    simp_rw [hterm]
    exact (Fintype.prod_sum fun (i : Fin T.b) (u : SpinConfig (T.VAt (n + 1))) ↦
      finiteVolumeKernel T.rule (T.block n) (T.restrictToPiece n i τ) u * Real.exp (-H u)).symm
  have hpiece_rgt : ∀ i : Fin T.b,
      -Real.log (∑ u : SpinConfig (T.VAt (n + 1)),
        finiteVolumeKernel T.rule (T.block n) (T.restrictToPiece n i τ) u * Real.exp (-H u)) =
      T.levelRGT n H σ := by
    intro i
    change T.levelRGT n H (T.restrictToPiece n i τ) = T.levelRGT n H σ
    rw [T.restrictToPiece_pullbackConfig n i σ]
  have hpos_i : ∀ i : Fin T.b,
      0 < ∑ u : SpinConfig (T.VAt (n + 1)),
        finiteVolumeKernel T.rule (T.block n) (T.restrictToPiece n i τ) u * Real.exp (-H u) :=
    fun i ↦ finiteRGTSum_pos T.rule (T.block n) H _
  dsimp [normProj, levelRGT]
  rw [finiteRGT_apply, finiteRGT_apply]
  have hsub : n + 1 - n = 1 := by omega
  rw [hsub, pow_one]
  change (T.b : ℝ)⁻¹ *
      (-Real.log (∑ s : SpinConfig (T.VAt (n + 2)),
        finiteVolumeKernel T.rule (T.block (n + 1)) τ s *
          Real.exp (-T.pieceSumHamiltonian (n + 1) H s))) =
    -Real.log (∑ s : SpinConfig (T.VAt (n + 1)),
      finiteVolumeKernel T.rule (T.block n) σ s * Real.exp (-H s))
  rw [hprod_sum, Real.log_prod (fun i _ ↦ (hpos_i i).ne')]
  have hsum_eq :
      -(∑ i : Fin T.b, Real.log (∑ u : SpinConfig (T.VAt (n + 1)),
        finiteVolumeKernel T.rule (T.block n) (T.restrictToPiece n i τ) u * Real.exp (-H u))) =
      ∑ i : Fin T.b, T.levelRGT n H σ := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ hpiece_rgt i
  rw [hsum_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change (T.b : ℝ)⁻¹ * ((T.b : ℝ) * T.levelRGT n H σ) = T.levelRGT n H σ
  exact inv_mul_cancel_left₀ T.b_cast_ne_zero _

/-- Base step `n - m = 2` of Lemma 2.4 (`Section 2.1`, lines 598–620):
`‖ω_{k+1,k} R_{k+2} H_{k+2} - R_{k+1} H_{k+1}‖_∞ ≤ b⁻¹ ‖ΔH_{k+2}‖_∞`. -/
theorem normProj_levelRGT_sub_le_defect (H : T.InverseLimitSpace) (k : ℕ) :
    configSupNorm (T.normProj (Nat.le_succ k) (T.levelRGT (k + 1) (H.level (k + 2))) -
        T.levelRGT k (H.level (k + 1))) ≤
      (T.b : ℝ)⁻¹ * configSupNorm (T.defect H (k + 1)) := by
  have hcomm : T.levelRGT k (H.level (k + 1)) =
      T.normProj (Nat.le_succ k)
        (T.levelRGT (k + 1) (T.pieceSumHamiltonian (k + 1) (H.level (k + 1)))) := by
    ext σ
    exact (T.normProj_levelRGT_pieceSum k (H.level (k + 1)) σ).symm
  rw [hcomm, ← T.normProj_sub]
  have hproj := T.configSupNorm_normProj_le (Nat.le_succ k)
    (T.levelRGT (k + 1) (H.level (k + 2)) -
      T.levelRGT (k + 1) (T.pieceSumHamiltonian (k + 1) (H.level (k + 1))))
  have hsub : k + 1 - k = 1 := by omega
  rw [hsub, pow_one] at hproj
  refine hproj.trans (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr T.b_cast_pos.le))
  exact lemma_2_3 T.rule (T.block (k + 1)) (H.level (k + 2))
    (T.pieceSumHamiltonian (k + 1) (H.level (k + 1)))

/-- Unprojected step bound `‖R_{m+1} H_{m+1} - ∑_{i=1}^b R_m H_m(·_{Q_i^{m+1}})‖_∞ ≤ ‖ΔH_{m+1}‖_∞`
used in the proof of Theorem 2.6 (`Section 2.1`, eq. 688). -/
theorem levelRGT_sub_pieceSum_levelRGT_le_defect (H : T.InverseLimitSpace) (m : ℕ) :
    configSupNorm (fun σ : SpinConfig (T.VAt (m + 1)) ↦
      T.levelRGT (m + 1) (H.level (m + 2)) σ -
        ∑ i : Fin T.b, T.levelRGT m (H.level (m + 1)) (T.restrictToPiece m i σ)) ≤
      configSupNorm (T.defect H (m + 1)) := by
  have hdecouple : ∀ σ : SpinConfig (T.VAt (m + 1)),
      T.levelRGT (m + 1) (T.pieceSumHamiltonian (m + 1) (H.level (m + 1))) σ =
        ∑ i : Fin T.b, T.levelRGT m (H.level (m + 1)) (T.restrictToPiece m i σ) := by
    intro σ
    let ePiece : SpinConfig (T.VAt (m + 2)) ≃ (Fin T.b → SpinConfig (T.VAt (m + 1))) :=
      { toFun := fun s i x ↦ T.restrictToPiece (m + 1) i s x
        invFun := fun f v ↦
          let p := (T.fundDomPartition (m + 1)).pieceVertexEquiv.symm v
          f p.1 p.2
        left_inv := fun s ↦ by ext v; simp [restrictToPiece]
        right_inv := fun f ↦ by ext i x; simp [restrictToPiece] }
    have hker : ∀ s : SpinConfig (T.VAt (m + 2)),
        finiteVolumeKernel T.rule (T.block (m + 1)) σ s =
          ∏ i : Fin T.b, finiteVolumeKernel T.rule (T.block m)
            (T.restrictToPiece m i σ) (ePiece s i) := by
      intro s
      rw [finiteVolumeKernel_apply, ← Equiv.prod_comp (T.fundDomPartition m).pieceVertexEquiv,
        Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun x _ ↦ ?_
      obtain ⟨perm, hperm_mem, hperm⟩ := T.block_piece_compat m i x
      have hfun : (fun j : Fin T.b ↦
          s (T.block (m + 1) ((T.fundDomPartition m).pieceVertexEquiv (i, x), j))) =
          (fun j : Fin T.b ↦ ePiece s i (T.block m (x, perm.symm j))) := by
        ext j
        have hp := hperm (perm.symm j)
        simp only [Equiv.apply_symm_apply] at hp
        change s (T.block (m + 1) ((T.fundDomPartition m).pieceVertexEquiv (i, x), j)) =
          s ((T.fundDomPartition (m + 1)).pieceVertexEquiv (i, T.block m (x, perm.symm j)))
        rw [hp]
      rw [hfun]
      have hcomp : (fun j : Fin T.b ↦ ePiece s i (T.block m (x, perm.symm j))) =
          (fun j : Fin T.b ↦ ePiece s i (T.block m (x, j))) ∘ ⇑perm⁻¹ := rfl
      rw [hcomp, T.rule.perm_symm (T.rule.blockSym.inv_mem hperm_mem)]
      rfl
    have hprod_sum :
        (∑ s : SpinConfig (T.VAt (m + 2)),
          finiteVolumeKernel T.rule (T.block (m + 1)) σ s *
            Real.exp (-T.pieceSumHamiltonian (m + 1) (H.level (m + 1)) s)) =
        ∏ i : Fin T.b, ∑ u : SpinConfig (T.VAt (m + 1)),
          finiteVolumeKernel T.rule (T.block m) (T.restrictToPiece m i σ) u *
            Real.exp (-H.level (m + 1) u) := by
      rw [← Equiv.sum_comp ePiece.symm]
      have hterm : ∀ f : Fin T.b → SpinConfig (T.VAt (m + 1)),
          finiteVolumeKernel T.rule (T.block (m + 1)) σ (ePiece.symm f) *
            Real.exp (-T.pieceSumHamiltonian (m + 1) (H.level (m + 1)) (ePiece.symm f)) =
          ∏ i : Fin T.b,
            (finiteVolumeKernel T.rule (T.block m) (T.restrictToPiece m i σ) (f i) *
              Real.exp (-H.level (m + 1) (f i))) := by
        intro f
        rw [hker (ePiece.symm f), Equiv.apply_symm_apply]
        have hHsum : T.pieceSumHamiltonian (m + 1) (H.level (m + 1)) (ePiece.symm f) =
            ∑ i : Fin T.b, H.level (m + 1) (f i) := by
          dsimp [pieceSumHamiltonian]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          change H.level (m + 1) (ePiece (ePiece.symm f) i) = H.level (m + 1) (f i)
          rw [Equiv.apply_symm_apply]
        rw [hHsum, ← Finset.sum_neg_distrib, Real.exp_sum, ← Finset.prod_mul_distrib]
      simp_rw [hterm]
      exact (Fintype.prod_sum fun (i : Fin T.b) (u : SpinConfig (T.VAt (m + 1))) ↦
        finiteVolumeKernel T.rule (T.block m) (T.restrictToPiece m i σ) u *
          Real.exp (-H.level (m + 1) u)).symm
    have hpos_i : ∀ i : Fin T.b,
        0 < ∑ u : SpinConfig (T.VAt (m + 1)),
          finiteVolumeKernel T.rule (T.block m) (T.restrictToPiece m i σ) u *
            Real.exp (-H.level (m + 1) u) :=
      fun i ↦ finiteRGTSum_pos T.rule (T.block m) (H.level (m + 1)) _
    dsimp [levelRGT]
    rw [finiteRGT_apply, hprod_sum, Real.log_prod (fun i _ ↦ (hpos_i i).ne'),
      ← Finset.sum_neg_distrib]
    simp_rw [finiteRGT_apply]
  simp_rw [← hdecouple]
  exact lemma_2_3 T.rule (T.block (m + 1)) (H.level (m + 2))
    (T.pieceSumHamiltonian (m + 1) (H.level (m + 1)))

/-- **Lemma 2.4 (`Lem4`)**: for any `H ∈ 𝒱_∞` and `m + 1 ≤ n` (writing `n = m + 1 + d`),
`‖ω_{n-1,m} R_n H_n - R_{m+1} H_{m+1}‖_∞ ≤ ∑_{j=0}^{d-1} b^{-(j+1)} ‖ΔH_{m+2+j}‖_∞`, i.e.
`∑_{k=m+2}^n b^{-(k-1-m)} ‖ΔH_k‖_∞` (`main.tex`, eq. 593). -/
theorem lemma_2_4 (H : T.InverseLimitSpace) (m d : ℕ) :
    configSupNorm (T.rgtApproxSeq H m d - T.levelRGT m (H.level (m + 1))) ≤
      ∑ j ∈ Finset.range d, ((T.b : ℝ) ^ (j + 1))⁻¹ * configSupNorm (T.defect H (m + 1 + j)) := by
  induction d with
  | zero =>
    simp [rgtApproxSeq]
  | succ d ih =>
    have hsplit : T.rgtApproxSeq H m (d + 1) - T.levelRGT m (H.level (m + 1)) =
        (T.rgtApproxSeq H m (d + 1) - T.rgtApproxSeq H m d) +
          (T.rgtApproxSeq H m d - T.levelRGT m (H.level (m + 1))) := by
      ext σ; simp
    rw [Finset.sum_range_succ, hsplit]
    refine (configSupNorm_add_le _ _).trans ?_
    rw [add_comm]
    refine add_le_add ih ?_
    have hstep : T.rgtApproxSeq H m (d + 1) - T.rgtApproxSeq H m d =
        T.normProj (Nat.le_add_right m d)
          (T.normProj (Nat.le_succ (m + d)) (T.levelRGT (m + d + 1) (H.level (m + d + 2))) -
            T.levelRGT (m + d) (H.level (m + d + 1))) := by
      rw [T.normProj_sub, T.normProj_comp]
      rfl
    rw [hstep]
    have hproj := T.configSupNorm_normProj_le (Nat.le_add_right m d)
      (T.normProj (Nat.le_succ (m + d)) (T.levelRGT (m + d + 1) (H.level (m + d + 2))) -
        T.levelRGT (m + d) (H.level (m + d + 1)))
    have hsub : m + d - m = d := by omega
    rw [hsub] at hproj
    have hbase := T.normProj_levelRGT_sub_le_defect H (m + d)
    calc configSupNorm
          (T.normProj (Nat.le_add_right m d)
            (T.normProj (Nat.le_succ (m + d)) (T.levelRGT (m + d + 1) (H.level (m + d + 2))) -
              T.levelRGT (m + d) (H.level (m + d + 1))))
        ≤ ((T.b : ℝ) ^ d)⁻¹ * ((T.b : ℝ)⁻¹ * configSupNorm (T.defect H (m + d + 1))) :=
          hproj.trans (mul_le_mul_of_nonneg_left hbase
            (inv_nonneg.mpr (pow_nonneg T.b_cast_pos.le d)))
      _ = ((T.b : ℝ) ^ (d + 1))⁻¹ * configSupNorm (T.defect H (m + 1 + d)) := by
          have hidx : m + d + 1 = m + 1 + d := by omega
          rw [hidx, pow_succ, mul_inv, ← mul_assoc]

/-- Consecutive-term bound `‖ω_{n,m} R_{n+1} H_{n+1} - ω_{n-1,m} R_n H_n‖_∞ ≤
b^{-(d+1)} ‖ΔH_{m+d+2}‖_∞` (`Section 2.1`, eq. 631). -/
theorem rgtApproxSeq_succ_sub_le (H : T.InverseLimitSpace) (m d : ℕ) :
    configSupNorm (T.rgtApproxSeq H m (d + 1) - T.rgtApproxSeq H m d) ≤
      ((T.b : ℝ) ^ (d + 1))⁻¹ * configSupNorm (T.defect H (m + 1 + d)) := by
  have hstep : T.rgtApproxSeq H m (d + 1) - T.rgtApproxSeq H m d =
      T.normProj (Nat.le_add_right m d)
        (T.normProj (Nat.le_succ (m + d)) (T.levelRGT (m + d + 1) (H.level (m + d + 2))) -
          T.levelRGT (m + d) (H.level (m + d + 1))) := by
    rw [T.normProj_sub, T.normProj_comp]
    rfl
  rw [hstep]
  have hproj := T.configSupNorm_normProj_le (Nat.le_add_right m d)
    (T.normProj (Nat.le_succ (m + d)) (T.levelRGT (m + d + 1) (H.level (m + d + 2))) -
      T.levelRGT (m + d) (H.level (m + d + 1)))
  have hsub : m + d - m = d := by omega
  rw [hsub] at hproj
  refine hproj.trans ?_
  calc ((T.b : ℝ) ^ d)⁻¹ *
        configSupNorm (T.normProj (Nat.le_succ (m + d))
          (T.levelRGT (m + d + 1) (H.level (m + d + 2))) -
          T.levelRGT (m + d) (H.level (m + d + 1)))
      ≤ ((T.b : ℝ) ^ d)⁻¹ * ((T.b : ℝ)⁻¹ * configSupNorm (T.defect H (m + d + 1))) :=
        mul_le_mul_of_nonneg_left (T.normProj_levelRGT_sub_le_defect H (m + d))
          (inv_nonneg.mpr (pow_nonneg T.b_cast_pos.le d))
    _ = ((T.b : ℝ) ^ (d + 1))⁻¹ * configSupNorm (T.defect H (m + 1 + d)) := by
        have hidx : m + d + 1 = m + 1 + d := by omega
        rw [hidx, pow_succ, mul_inv, ← mul_assoc]

/-! ### Physical Subspace `𝒱_phys`, Theorem 2.5 (`Thm1`), and Theorem 2.6 (`Thm2`) -/

/-- Predicate defining the physical subspace `𝒱_phys ⊆ 𝒱_∞` (`Theorem 2.5`, eq. 642):
`∃ C > 0, ∃ α ∈ [0, 1), ∀ n ≥ 1, ‖Δv_n‖_∞ ≤ C b^{α n}` (here `T.defect v k` is `Δv_{k+1}`). -/
def IsPhysical (v : T.InverseLimitSpace) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ α : ℝ, 0 ≤ α ∧ α < 1 ∧
    ∀ k : ℕ, configSupNorm (T.defect v k) ≤ C * ((T.b : ℝ) ^ α) ^ (k + 1)

theorem defect_zero (k : ℕ) : T.defect 0 k = 0 := by
  ext σ
  simp [defect, pieceSumHamiltonian]

theorem defect_add (u v : T.InverseLimitSpace) (k : ℕ) :
    T.defect (u + v) k = T.defect u k + T.defect v k := by
  ext σ
  dsimp [defect, pieceSumHamiltonian]
  rw [Finset.sum_add_distrib]
  ring

theorem defect_smul (c : ℝ) (v : T.InverseLimitSpace) (k : ℕ) :
    T.defect (c • v) k = c • T.defect v k := by
  ext σ
  dsimp [defect, pieceSumHamiltonian]
  rw [← Finset.mul_sum]
  ring

/-- The physical subspace `𝒱_phys` as an `ℝ`-submodule of `𝒱_∞` (`Theorem 2.5`, eq. 642). -/
def PhysicalSubspace : Submodule ℝ T.InverseLimitSpace where
  carrier := {v | T.IsPhysical v}
  zero_mem' := ⟨1, zero_lt_one, 0, le_rfl, zero_lt_one, fun k ↦ by
    rw [T.defect_zero k, configSupNorm_zero]
    positivity⟩
  add_mem' := by
    rintro u v ⟨Cu, hCu, αu, hαu0, hαu1, hu⟩ ⟨Cv, hCv, αv, hαv0, hαv1, hv⟩
    refine ⟨Cu + Cv, add_pos hCu hCv, max αu αv, le_max_of_le_left hαu0,
      max_lt hαu1 hαv1, fun k ↦ ?_⟩
    rw [T.defect_add u v k]
    have hbu : (T.b : ℝ) ^ αu ≤ (T.b : ℝ) ^ max αu αv :=
      Real.rpow_le_rpow_of_exponent_le T.one_lt_b_cast.le (le_max_left αu αv)
    have hbv : (T.b : ℝ) ^ αv ≤ (T.b : ℝ) ^ max αu αv :=
      Real.rpow_le_rpow_of_exponent_le T.one_lt_b_cast.le (le_max_right αu αv)
    calc configSupNorm (T.defect u k + T.defect v k)
        ≤ configSupNorm (T.defect u k) + configSupNorm (T.defect v k) :=
          configSupNorm_add_le _ _
      _ ≤ Cu * ((T.b : ℝ) ^ αu) ^ (k + 1) + Cv * ((T.b : ℝ) ^ αv) ^ (k + 1) :=
          add_le_add (hu k) (hv k)
      _ ≤ Cu * ((T.b : ℝ) ^ max αu αv) ^ (k + 1) + Cv * ((T.b : ℝ) ^ max αu αv) ^ (k + 1) :=
          add_le_add
            (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (Real.rpow_nonneg T.b_cast_pos.le _) hbu _) hCu.le)
            (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (Real.rpow_nonneg T.b_cast_pos.le _) hbv _) hCv.le)
      _ = (Cu + Cv) * ((T.b : ℝ) ^ max αu αv) ^ (k + 1) := by ring
  smul_mem' := by
    rintro c v ⟨C, hC, α, hα0, hα1, hv⟩
    refine ⟨(|c| + 1) * C, mul_pos (by positivity) hC, α, hα0, hα1, fun k ↦ ?_⟩
    rw [T.defect_smul c v k, configSupNorm_smul]
    calc |c| * configSupNorm (T.defect v k)
        ≤ |c| * (C * ((T.b : ℝ) ^ α) ^ (k + 1)) :=
          mul_le_mul_of_nonneg_left (hv k) (abs_nonneg c)
      _ ≤ (|c| + 1) * C * ((T.b : ℝ) ^ α) ^ (k + 1) := by
          have hpow : 0 ≤ ((T.b : ℝ) ^ α) ^ (k + 1) :=
            pow_nonneg (Real.rpow_nonneg T.b_cast_pos.le _) _
          nlinarith

/-- Geometric ratio `r(α) := b^α / b = b^{α - 1} ∈ (0, 1)` for `α < 1`. -/
noncomputable def defectRatio (α : ℝ) : ℝ := (T.b : ℝ) ^ α / (T.b : ℝ)

theorem defectRatio_def (α : ℝ) : T.defectRatio α = (T.b : ℝ) ^ α / (T.b : ℝ) := rfl

theorem defectRatio_nonneg (α : ℝ) : 0 ≤ T.defectRatio α :=
  div_nonneg (Real.rpow_nonneg T.b_cast_pos.le α) T.b_cast_pos.le

theorem defectRatio_lt_one {α : ℝ} (hα : α < 1) : T.defectRatio α < 1 := by
  dsimp [defectRatio]
  rw [div_lt_one T.b_cast_pos]
  simpa using Real.rpow_lt_rpow_of_exponent_lt T.one_lt_b_cast hα

theorem summable_defectRatio_pow {α : ℝ} (hα : α < 1) :
    Summable fun n : ℕ ↦ (T.defectRatio α) ^ n :=
  summable_geometric_of_lt_one (T.defectRatio_nonneg α) (T.defectRatio_lt_one hα)

/-- **Theorem 2.5 (`Thm1`)**: the physical subspace `𝒱_phys` is contained in the domain `𝒟(R)` of
the inverse-limit renormalization group transformation: `(PhysicalSubspace : Set 𝒱_∞) ⊆ RGTDomain`.
-/
theorem theorem_2_5 : (T.PhysicalSubspace : Set T.InverseLimitSpace) ⊆ T.RGTDomain := by
  rintro H ⟨C, hC, α, _hα0, hα1, hH⟩ m
  let r : ℝ := T.defectRatio α
  have hr_sum : Summable fun d : ℕ ↦ C * ((T.b : ℝ) ^ α) ^ (m + 1) * r ^ (d + 1) := by
    refine ((T.summable_defectRatio_pow hα1).comp_injective (Nat.succ_injective)).mul_left _
  have hdiff_sum : Summable fun d : ℕ ↦ ‖T.rgtApproxSeq H m (d + 1) - T.rgtApproxSeq H m d‖ := by
    refine Summable.of_nonneg_of_le (fun d ↦ norm_nonneg _) (fun d ↦ ?_) hr_sum
    rw [← configSupNorm_eq_norm]
    refine (T.rgtApproxSeq_succ_sub_le H m d).trans ?_
    have hdef := hH (m + 1 + d)
    calc ((T.b : ℝ) ^ (d + 1))⁻¹ * configSupNorm (T.defect H (m + 1 + d))
        ≤ ((T.b : ℝ) ^ (d + 1))⁻¹ * (C * ((T.b : ℝ) ^ α) ^ (m + 1 + d + 1)) :=
          mul_le_mul_of_nonneg_left hdef (inv_nonneg.mpr (pow_nonneg T.b_cast_pos.le _))
      _ = C * ((T.b : ℝ) ^ α) ^ (m + 1) * r ^ (d + 1) := by
          dsimp [r, defectRatio]
          have hexp : m + 1 + d + 1 = (m + 1) + (d + 1) := by omega
          rw [hexp, pow_add, div_pow, inv_mul_eq_div]
          simp only [div_eq_mul_inv]
          ring
  exact lemma_2_2 hdiff_sum

/-- Tail error bound from Lemma 2.4 on `𝒱_phys`:
`‖(R H)_m - ω_{m+d,m} R_{m+d+1} H_{m+d+1}‖_∞ ≤ C (b^α)^{m+1} r^{d+1} / (1 - r)`
(`Section 2.1`, lines 674–701 & 895–900). -/
theorem configSupNorm_limitRGT_sub_rgtApprox_le {H : T.InverseLimitSpace}
    {C α : ℝ} (hC : 0 < C) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hH : ∀ k : ℕ, configSupNorm (T.defect H k) ≤ C * ((T.b : ℝ) ^ α) ^ (k + 1))
    (m d : ℕ) :
    configSupNorm ((T.limitRGTOnDomain H (T.theorem_2_5 ⟨C, hC, α, hα0, hα1, hH⟩)).level m -
        T.rgtApproxSeq H m d) ≤
      C * ((T.b : ℝ) ^ α) ^ (m + 1) * (T.defectRatio α) ^ (d + 1) / (1 - T.defectRatio α) := by
  set hdom := T.theorem_2_5 ⟨C, hC, α, hα0, hα1, hH⟩
  let r : ℝ := T.defectRatio α
  have hr0 : 0 ≤ r := T.defectRatio_nonneg α
  have hr1 : r < 1 := T.defectRatio_lt_one hα1
  have hN : ∀ N : ℕ,
      configSupNorm (T.rgtApproxSeq H m (d + N) - T.rgtApproxSeq H m d) ≤
        C * ((T.b : ℝ) ^ α) ^ (m + 1) * r ^ (d + 1) / (1 - r) := by
    intro N
    have htele : configSupNorm (T.rgtApproxSeq H m (d + N) - T.rgtApproxSeq H m d) ≤
        ∑ j ∈ Finset.range N, C * ((T.b : ℝ) ^ α) ^ (m + 1) * r ^ (d + 1) * r ^ j := by
      induction N with
      | zero => simp
      | succ N ih =>
        have hsplit : T.rgtApproxSeq H m (d + (N + 1)) - T.rgtApproxSeq H m d =
            (T.rgtApproxSeq H m (d + N + 1) - T.rgtApproxSeq H m (d + N)) +
              (T.rgtApproxSeq H m (d + N) - T.rgtApproxSeq H m d) := by
          ext σ; simp [Nat.add_assoc]
        rw [Finset.sum_range_succ, hsplit]
        refine (configSupNorm_add_le _ _).trans ?_
        rw [add_comm]
        refine add_le_add ih ?_
        refine (T.rgtApproxSeq_succ_sub_le H m (d + N)).trans ?_
        have hdef := hH (m + 1 + (d + N))
        calc ((T.b : ℝ) ^ (d + N + 1))⁻¹ * configSupNorm (T.defect H (m + 1 + (d + N)))
            ≤ ((T.b : ℝ) ^ (d + N + 1))⁻¹ * (C * ((T.b : ℝ) ^ α) ^ (m + 1 + (d + N) + 1)) :=
              mul_le_mul_of_nonneg_left hdef (inv_nonneg.mpr (pow_nonneg T.b_cast_pos.le _))
          _ = C * ((T.b : ℝ) ^ α) ^ (m + 1) * r ^ (d + 1) * r ^ N := by
              dsimp [r, defectRatio]
              have hexp : m + 1 + (d + N) + 1 = (m + 1) + (d + 1) + N := by omega
              have hexp2 : d + N + 1 = (d + 1) + N := by omega
              rw [hexp, hexp2, pow_add, pow_add, pow_add, div_pow, div_pow, inv_mul_eq_div]
              simp only [div_eq_mul_inv]
              ring
    refine htele.trans ?_
    rw [← Finset.mul_sum]
    have hgeom : ∑ j ∈ Finset.range N, r ^ j ≤ (1 - r)⁻¹ :=
      (T.summable_defectRatio_pow hα1).sum_le_tsum (Finset.range N) (fun j _ ↦ pow_nonneg hr0 j)
        |>.trans_eq (tsum_geometric_of_lt_one hr0 hr1)
    have hcoef : 0 ≤ C * ((T.b : ℝ) ^ α) ^ (m + 1) * r ^ (d + 1) :=
      mul_nonneg (mul_nonneg hC.le (pow_nonneg (Real.rpow_nonneg T.b_cast_pos.le _) _))
        (pow_nonneg hr0 _)
    simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hgeom hcoef
  rw [configSupNorm_eq_norm]
  have htend : Tendsto (fun N : ℕ ↦ ‖T.rgtApproxSeq H m (d + N) - T.rgtApproxSeq H m d‖)
      atTop (𝓝 ‖(T.limitRGTOnDomain H hdom).level m - T.rgtApproxSeq H m d‖) := by
    have ht := (tendsto_add_atTop_iff_nat d).mpr (T.tendsto_rgtApproxSeq_limitRGTOnDomain H hdom m)
    have hadd : (fun N : ℕ ↦ T.rgtApproxSeq H m (N + d)) = fun N : ℕ ↦ T.rgtApproxSeq H m (d + N) :=
      funext fun N ↦ by rw [add_comm]
    rw [hadd] at ht
    exact (ht.sub tendsto_const_nhds).norm
  exact le_of_tendsto htend (Eventually.of_forall fun N ↦ by
    rw [← configSupNorm_eq_norm]
    exact hN N)

/-- **Theorem 2.6 (`Thm2`)**: the physical subspace `𝒱_phys` is invariant under `R`: for every
`H ∈ 𝒱_phys` with parameters `(C, α)`, `G = R H` belongs to `𝒱_phys` with the same exponent `α`
and explicit constant `C̃ = C (b^α (1 + b^{α-1}) / (1 - b^{α-1}) + b^α)` (`main.tex`, eq. 708). -/
theorem theorem_2_6_bound {H : T.InverseLimitSpace} {C α : ℝ}
    (hC : 0 < C) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hH : ∀ k : ℕ, configSupNorm (T.defect H k) ≤ C * ((T.b : ℝ) ^ α) ^ (k + 1)) :
    let hv : H ∈ T.RGTDomain := T.theorem_2_5 ⟨C, hC, α, hα0, hα1, hH⟩
    let G := T.limitRGTOnDomain H hv
    let r := T.defectRatio α
    let Ctilde := C * ((T.b : ℝ) ^ α * (1 + r) / (1 - r) + (T.b : ℝ) ^ α)
    0 < Ctilde ∧ ∀ m : ℕ, configSupNorm (T.defect G m) ≤ Ctilde * ((T.b : ℝ) ^ α) ^ (m + 1) := by
  intro hv G r Ctilde
  have hr0 : 0 ≤ r := T.defectRatio_nonneg α
  have hr1 : r < 1 := T.defectRatio_lt_one hα1
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hbα_pos : 0 < (T.b : ℝ) ^ α := Real.rpow_pos_of_pos T.b_cast_pos α
  have hCtilde_pos : 0 < Ctilde := by
    dsimp [Ctilde]
    positivity
  refine ⟨hCtilde_pos, fun m ↦ ?_⟩
  have htail₁ : configSupNorm (G.level (m + 1) - T.levelRGT (m + 1) (H.level (m + 2))) ≤
      C * ((T.b : ℝ) ^ α) ^ (m + 2) * r / (1 - r) := by
    simpa [G, r, rgtApproxSeq, pow_one] using
      T.configSupNorm_limitRGT_sub_rgtApprox_le hC hα0 hα1 hH (m + 1) 0
  have htail₂ : configSupNorm (G.level m - T.levelRGT m (H.level (m + 1))) ≤
      C * ((T.b : ℝ) ^ α) ^ (m + 1) * r / (1 - r) := by
    simpa [G, r, rgtApproxSeq, pow_one] using
      T.configSupNorm_limitRGT_sub_rgtApprox_le hC hα0 hα1 hH m 0
  have hmid : configSupNorm (fun σ : SpinConfig (T.VAt (m + 1)) ↦
      T.levelRGT (m + 1) (H.level (m + 2)) σ -
        ∑ i : Fin T.b, T.levelRGT m (H.level (m + 1)) (T.restrictToPiece m i σ)) ≤
      C * ((T.b : ℝ) ^ α) ^ (m + 2) :=
    (T.levelRGT_sub_pieceSum_levelRGT_le_defect H m).trans (hH (m + 1))
  rw [configSupNorm_le_iff (mul_nonneg hCtilde_pos.le
    (pow_nonneg (Real.rpow_nonneg T.b_cast_pos.le _) _))]
  intro σ
  have hsplit : T.defect G m σ =
      (G.level (m + 1) σ - T.levelRGT (m + 1) (H.level (m + 2)) σ) +
      (T.levelRGT (m + 1) (H.level (m + 2)) σ -
        ∑ i : Fin T.b, T.levelRGT m (H.level (m + 1)) (T.restrictToPiece m i σ)) -
      ∑ i : Fin T.b,
        (G.level m (T.restrictToPiece m i σ) -
          T.levelRGT m (H.level (m + 1)) (T.restrictToPiece m i σ)) := by
    dsimp [defect, pieceSumHamiltonian]
    rw [Finset.sum_sub_distrib]
    ring
  rw [hsplit]
  have hb₁ := (abs_le_configSupNorm _ σ).trans htail₁
  have hb₂ := (abs_le_configSupNorm _ σ).trans hmid
  have hb₃ : |∑ i : Fin T.b,
      (G.level m (T.restrictToPiece m i σ) -
        T.levelRGT m (H.level (m + 1)) (T.restrictToPiece m i σ))| ≤
      (T.b : ℝ) * (C * ((T.b : ℝ) ^ α) ^ (m + 1) * r / (1 - r)) := by
    calc |∑ i : Fin T.b,
          (G.level m (T.restrictToPiece m i σ) -
            T.levelRGT m (H.level (m + 1)) (T.restrictToPiece m i σ))|
        ≤ ∑ i : Fin T.b,
            |G.level m (T.restrictToPiece m i σ) -
              T.levelRGT m (H.level (m + 1)) (T.restrictToPiece m i σ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin T.b, (C * ((T.b : ℝ) ^ α) ^ (m + 1) * r / (1 - r)) :=
          Finset.sum_le_sum fun i _ ↦
            (abs_le_configSupNorm (G.level m - T.levelRGT m (H.level (m + 1)))
              (T.restrictToPiece m i σ)).trans htail₂
      _ = (T.b : ℝ) * (C * ((T.b : ℝ) ^ α) ^ (m + 1) * r / (1 - r)) := by
          simp
  set A₁ : ℝ := G.level (m + 1) σ - T.levelRGT (m + 1) (H.level (m + 2)) σ
  set A₂ : ℝ := T.levelRGT (m + 1) (H.level (m + 2)) σ -
    ∑ i : Fin T.b, T.levelRGT m (H.level (m + 1)) (T.restrictToPiece m i σ)
  set A₃ : ℝ := ∑ i : Fin T.b,
    (G.level m (T.restrictToPiece m i σ) -
      T.levelRGT m (H.level (m + 1)) (T.restrictToPiece m i σ))
  have htri : |A₁ + A₂ - A₃| ≤
      C * ((T.b : ℝ) ^ α) ^ (m + 2) * r / (1 - r) +
        C * ((T.b : ℝ) ^ α) ^ (m + 2) +
        (T.b : ℝ) * (C * ((T.b : ℝ) ^ α) ^ (m + 1) * r / (1 - r)) := by
    calc |A₁ + A₂ - A₃| ≤ |A₁ + A₂| + |A₃| := abs_sub _ _
      _ ≤ (|A₁| + |A₂|) + |A₃| := add_le_add_left (abs_add_le A₁ A₂) |A₃|
      _ ≤ _ := add_le_add (add_le_add hb₁ hb₂) hb₃
  refine htri.trans_eq ?_
  dsimp [Ctilde]
  have hbr : (T.b : ℝ) * r = (T.b : ℝ) ^ α := by
    dsimp [r, defectRatio]
    exact mul_div_cancel₀ _ T.b_cast_ne_zero
  have hm2 : ((T.b : ℝ) ^ α) ^ (m + 2) = ((T.b : ℝ) ^ α) ^ (m + 1) * (T.b : ℝ) ^ α :=
    pow_succ _ (m + 1)
  rw [hm2]
  calc C * (((T.b : ℝ) ^ α) ^ (m + 1) * (T.b : ℝ) ^ α) * r / (1 - r) +
        C * (((T.b : ℝ) ^ α) ^ (m + 1) * (T.b : ℝ) ^ α) +
        (T.b : ℝ) * (C * ((T.b : ℝ) ^ α) ^ (m + 1) * r / (1 - r))
      = C * ((T.b : ℝ) ^ α) ^ (m + 1) *
          ((T.b : ℝ) ^ α * r / (1 - r) + ((T.b : ℝ) * r) / (1 - r) + (T.b : ℝ) ^ α) := by
        ring
    _ = C * ((T.b : ℝ) ^ α * (1 + r) / (1 - r) + (T.b : ℝ) ^ α) * ((T.b : ℝ) ^ α) ^ (m + 1) := by
        rw [hbr]
        ring

/-- **Theorem 2.6 (`Thm2`)**: `R(𝒱_phys) ⊆ 𝒱_phys`. -/
theorem theorem_2_6 (H : T.PhysicalSubspace) :
    T.limitRGTOnDomain H.1 (T.theorem_2_5 H.2) ∈ T.PhysicalSubspace := by
  obtain ⟨C, hC, α, hα0, hα1, hH⟩ := H.2
  obtain ⟨hCtilde, hbound⟩ := T.theorem_2_6_bound hC hα0 hα1 hH
  exact ⟨_, hCtilde, α, hα0, hα1, hbound⟩

/-- The pathology-free inverse-limit renormalization group transformation
`R : 𝒱_phys → 𝒱_phys` (`Section 2.1`, line 713). -/
noncomputable def limitRGT (H : T.PhysicalSubspace) : T.PhysicalSubspace :=
  ⟨T.limitRGTOnDomain H.1 (T.theorem_2_5 H.2), T.theorem_2_6 H⟩

theorem tendsto_rgtApproxSeq_limitRGT (H : T.PhysicalSubspace) (m : ℕ) :
    Tendsto (T.rgtApproxSeq H.1 m) atTop (𝓝 ((T.limitRGT H).1.level m)) :=
  T.tendsto_rgtApproxSeq_limitRGTOnDomain H.1 (T.theorem_2_5 H.2) m

/-! ### Energy-Density Norm on `𝒱_phys` and Theorem 2.7 (`Thm3`) -/

/-- Level-`n` maximal energy density `‖H_n‖_∞ / |Λ_n|` (`Section 2.1`, lines 715–731). -/
noncomputable def levelEnergyDensity (v : T.InverseLimitSpace) (n : ℕ) : ℝ :=
  configSupNorm (v.level n) / (T.vol n : ℝ)

theorem levelEnergyDensity_def (v : T.InverseLimitSpace) (n : ℕ) :
    T.levelEnergyDensity v n = configSupNorm (v.level n) / (T.vol n : ℝ) := rfl

/-- Monotonicity `‖H_n‖_∞ / |Λ_n| ≤ ‖H_{n+1}‖_∞ / |Λ_{n+1}|` (`Section 2.1`, eq. 727). -/
theorem monotone_levelEnergyDensity (v : T.InverseLimitSpace) :
    Monotone (T.levelEnergyDensity v) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  dsimp [levelEnergyDensity]
  have hproj : ∀ σ : SpinConfig (T.VAt n),
      v.level (n + 1) (σ ∘ (T.proj (Nat.le_succ n)).toVertex) = (T.b : ℝ) * v.level n σ := by
    intro σ
    have hcompat := congrFun (v.proj_compat (Nat.le_succ n)) σ
    change ((T.b : ℝ) ^ (n + 1 - n))⁻¹ *
        v.level (n + 1) (fun x ↦ σ ((T.proj (Nat.le_succ n)).toVertex x)) = v.level n σ
      at hcompat
    have hsub : n + 1 - n = 1 := by omega
    rw [hsub, pow_one] at hcompat
    have hb := T.b_cast_ne_zero
    calc v.level (n + 1) (fun x ↦ σ ((T.proj (Nat.le_succ n)).toVertex x))
        = (T.b : ℝ) * ((T.b : ℝ)⁻¹ *
            v.level (n + 1) (fun x ↦ σ ((T.proj (Nat.le_succ n)).toVertex x))) := by
          rw [← mul_assoc, mul_inv_cancel₀ hb, one_mul]
      _ = (T.b : ℝ) * v.level n σ := by rw [hcompat]
  have hle := mul_configSupNorm_le_of_pullback_eq (T.proj (Nat.le_succ n)).toVertex
    (v.level (n + 1)) (v.level n) (T.b : ℝ) hproj
  rw [abs_of_pos T.b_cast_pos] at hle
  rw [T.vol_succ n, Nat.cast_mul, div_le_div_iff₀ (T.vol_cast_pos n)
    (mul_pos T.b_cast_pos (T.vol_cast_pos n))]
  calc configSupNorm (v.level n) * ((T.b : ℝ) * (T.vol n : ℝ))
      = ((T.b : ℝ) * configSupNorm (v.level n)) * (T.vol n : ℝ) := by ring
    _ ≤ configSupNorm (v.level (n + 1)) * (T.vol n : ℝ) :=
        mul_le_mul_of_nonneg_right hle (T.vol_cast_pos n).le

/-- One-step defect upper bound
`‖H_{n+1}‖_∞ / |Λ_{n+1}| ≤ ‖H_n‖_∞ / |Λ_n| + ‖ΔH_{n+1}‖_∞ / |Λ_{n+1}|`
(`Section 2.1`, eq. 715). -/
theorem levelEnergyDensity_succ_le (v : T.InverseLimitSpace) (n : ℕ) :
    T.levelEnergyDensity v (n + 1) ≤
      T.levelEnergyDensity v n + configSupNorm (T.defect v n) / (T.vol (n + 1) : ℝ) := by
  dsimp [levelEnergyDensity]
  have heq : v.level (n + 1) = T.pieceSumHamiltonian n (v.level n) + T.defect v n :=
    funext (T.level_succ_eq_pieceSum_add_defect v n)
  have hpiece : configSupNorm (T.pieceSumHamiltonian n (v.level n)) ≤
      (T.b : ℝ) * configSupNorm (v.level n) := by
    rw [configSupNorm_le_iff (mul_nonneg T.b_cast_pos.le (configSupNorm_nonneg _))]
    intro s
    calc |T.pieceSumHamiltonian n (v.level n) s|
        = |∑ i : Fin T.b, v.level n (T.restrictToPiece n i s)| := rfl
      _ ≤ ∑ i : Fin T.b, |v.level n (T.restrictToPiece n i s)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin T.b, configSupNorm (v.level n) :=
          Finset.sum_le_sum fun i _ ↦ abs_le_configSupNorm (v.level n) _
      _ = (T.b : ℝ) * configSupNorm (v.level n) := by simp
  have htot : configSupNorm (v.level (n + 1)) ≤
      (T.b : ℝ) * configSupNorm (v.level n) + configSupNorm (T.defect v n) := by
    rw [heq]
    exact (configSupNorm_add_le _ _).trans (add_le_add_left hpiece _)
  calc configSupNorm (v.level (n + 1)) / (T.vol (n + 1) : ℝ)
      ≤ ((T.b : ℝ) * configSupNorm (v.level n) + configSupNorm (T.defect v n)) /
          (T.vol (n + 1) : ℝ) :=
        div_le_div_of_nonneg_right htot (T.vol_cast_pos (n + 1)).le
    _ = (T.b : ℝ) * configSupNorm (v.level n) / ((T.b : ℝ) * (T.vol n : ℝ)) +
          configSupNorm (T.defect v n) / (T.vol (n + 1) : ℝ) := by
        rw [add_div, T.vol_succ n, Nat.cast_mul]
    _ = configSupNorm (v.level n) / (T.vol n : ℝ) +
          configSupNorm (T.defect v n) / (T.vol (n + 1) : ℝ) := by
        rw [mul_div_mul_left _ _ T.b_cast_ne_zero]

/-- Iterated upper bound `‖H_n‖_∞ / |Λ_n| ≤ ‖H_0‖_∞ / |Λ_0| + ∑_{k=1}^n ‖ΔH_k‖_∞ / |Λ_k|`
(`Section 2.1`, eq. 719). -/
theorem levelEnergyDensity_le_sum_defect (v : T.InverseLimitSpace) (n : ℕ) :
    T.levelEnergyDensity v n ≤
      T.levelEnergyDensity v 0 +
        ∑ k ∈ Finset.range n, configSupNorm (T.defect v k) / (T.vol (k + 1) : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← add_assoc]
    exact (T.levelEnergyDensity_succ_le v n).trans (add_le_add_left ih _)

theorem summable_defect_div_vol (H : T.PhysicalSubspace) :
    Summable fun k : ℕ ↦ configSupNorm (T.defect H.1 k) / (T.vol (k + 1) : ℝ) := by
  obtain ⟨C, hC, α, _hα0, hα1, hH⟩ := H.2
  refine Summable.of_nonneg_of_le
    (fun k ↦ div_nonneg (configSupNorm_nonneg _) (T.vol_cast_pos (k + 1)).le)
    (fun k ↦ ?_)
    (((T.summable_defectRatio_pow hα1).comp_injective Nat.succ_injective).mul_left
      (C / (T.vol 0 : ℝ)))
  calc configSupNorm (T.defect H.1 k) / (T.vol (k + 1) : ℝ)
      ≤ (C * ((T.b : ℝ) ^ α) ^ (k + 1)) / ((T.b : ℝ) ^ (k + 1) * (T.vol 0 : ℝ)) := by
        rw [← T.vol_cast_eq_pow_mul (k + 1)]
        exact div_le_div_of_nonneg_right (hH k) (T.vol_cast_pos (k + 1)).le
    _ = (C / (T.vol 0 : ℝ)) * (T.defectRatio α) ^ (k + 1) := by
        dsimp [defectRatio]
        rw [div_pow]
        ring

theorem bddAbove_levelEnergyDensity (H : T.PhysicalSubspace) :
    BddAbove (Set.range (T.levelEnergyDensity H.1)) := by
  refine ⟨T.levelEnergyDensity H.1 0 +
      ∑' k : ℕ, configSupNorm (T.defect H.1 k) / (T.vol (k + 1) : ℝ), ?_⟩
  rintro _ ⟨n, rfl⟩
  refine (T.levelEnergyDensity_le_sum_defect H.1 n).trans (add_le_add_right ?_ _)
  exact (T.summable_defect_div_vol H).sum_le_tsum (Finset.range n)
    fun k _ ↦ div_nonneg (configSupNorm_nonneg _) (T.vol_cast_pos (k + 1)).le

/-- Energy-density norm `‖H‖ := lim_{n → ∞} ‖H_n‖_∞ / |Λ_n| = ⨆ n, ‖H_n‖_∞ / |Λ_n|` on `𝒱_phys`
(`Section 2.1`, eq. 731). -/
noncomputable def energyDensityNorm (H : T.PhysicalSubspace) : ℝ :=
  ⨆ n : ℕ, T.levelEnergyDensity H.1 n

theorem energyDensityNorm_def (H : T.PhysicalSubspace) :
    T.energyDensityNorm H = ⨆ n : ℕ, T.levelEnergyDensity H.1 n := rfl

theorem tendsto_levelEnergyDensity (H : T.PhysicalSubspace) :
    Tendsto (T.levelEnergyDensity H.1) atTop (𝓝 (T.energyDensityNorm H)) :=
  tendsto_atTop_ciSup (T.monotone_levelEnergyDensity H.1) (T.bddAbove_levelEnergyDensity H)

theorem levelEnergyDensity_le_energyDensityNorm (H : T.PhysicalSubspace) (n : ℕ) :
    T.levelEnergyDensity H.1 n ≤ T.energyDensityNorm H :=
  le_ciSup (T.bddAbove_levelEnergyDensity H) n

theorem configSupNorm_level_le_vol_mul_energyDensityNorm (H : T.PhysicalSubspace) (n : ℕ) :
    configSupNorm (H.1.level n) ≤ (T.vol n : ℝ) * T.energyDensityNorm H := by
  have h := T.levelEnergyDensity_le_energyDensityNorm H n
  dsimp [levelEnergyDensity] at h
  rwa [div_le_iff₀ (T.vol_cast_pos n), mul_comm] at h

theorem energyDensityNorm_nonneg (H : T.PhysicalSubspace) : 0 ≤ T.energyDensityNorm H :=
  (div_nonneg (configSupNorm_nonneg _) (T.vol_cast_pos 0).le).trans
    (T.levelEnergyDensity_le_energyDensityNorm H 0)

theorem energyDensityNorm_le_iff {H : T.PhysicalSubspace} {M : ℝ} (_hM : 0 ≤ M) :
    T.energyDensityNorm H ≤ M ↔ ∀ n : ℕ, T.levelEnergyDensity H.1 n ≤ M :=
  ⟨fun h n ↦ (T.levelEnergyDensity_le_energyDensityNorm H n).trans h,
   fun h ↦ ciSup_le h⟩

theorem energyDensityNorm_zero : T.energyDensityNorm 0 = 0 := by
  apply le_antisymm _ (T.energyDensityNorm_nonneg 0)
  refine ciSup_le fun n ↦ ?_
  simp [levelEnergyDensity]

theorem energyDensityNorm_eq_zero_iff (H : T.PhysicalSubspace) :
    T.energyDensityNorm H = 0 ↔ H = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ T.energyDensityNorm_zero⟩
  apply Subtype.ext
  ext n σ
  have hle : configSupNorm (H.1.level n) ≤ 0 := by
    have := T.configSupNorm_level_le_vol_mul_energyDensityNorm H n
    rw [h0, mul_zero] at this
    exact this
  have hzero : H.1.level n = 0 :=
    (configSupNorm_eq_zero_iff _).mp (le_antisymm hle (configSupNorm_nonneg _))
  exact congrFun hzero σ

theorem energyDensityNorm_neg (H : T.PhysicalSubspace) :
    T.energyDensityNorm (-H) = T.energyDensityNorm H := by
  dsimp [energyDensityNorm, levelEnergyDensity]
  congr 1
  ext n
  rw [configSupNorm_neg]

theorem energyDensityNorm_add_le (G H : T.PhysicalSubspace) :
    T.energyDensityNorm (G + H) ≤ T.energyDensityNorm G + T.energyDensityNorm H := by
  refine ciSup_le fun n ↦ ?_
  calc T.levelEnergyDensity (G + H).1 n
      = configSupNorm (G.1.level n + H.1.level n) / (T.vol n : ℝ) := rfl
    _ ≤ (configSupNorm (G.1.level n) + configSupNorm (H.1.level n)) / (T.vol n : ℝ) :=
        div_le_div_of_nonneg_right (configSupNorm_add_le _ _) (T.vol_cast_pos n).le
    _ = T.levelEnergyDensity G.1 n + T.levelEnergyDensity H.1 n := add_div _ _ _
    _ ≤ T.energyDensityNorm G + T.energyDensityNorm H :=
        add_le_add (T.levelEnergyDensity_le_energyDensityNorm G n)
          (T.levelEnergyDensity_le_energyDensityNorm H n)

theorem energyDensityNorm_smul (c : ℝ) (H : T.PhysicalSubspace) :
    T.energyDensityNorm (c • H) = |c| * T.energyDensityNorm H := by
  apply le_antisymm
  · refine ciSup_le fun n ↦ ?_
    dsimp [levelEnergyDensity]
    rw [configSupNorm_smul, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (T.levelEnergyDensity_le_energyDensityNorm H n) (abs_nonneg c)
  · by_cases hc : c = 0
    · subst hc; simp [energyDensityNorm_zero]
    · have hpos : 0 < |c| := abs_pos.mpr hc
      rw [← le_div_iff₀' hpos]
      refine ciSup_le fun n ↦ ?_
      have hcn := T.levelEnergyDensity_le_energyDensityNorm (c • H) n
      dsimp [levelEnergyDensity] at hcn ⊢
      rw [configSupNorm_smul, mul_div_assoc] at hcn
      exact (le_div_iff₀' hpos).mpr hcn

noncomputable instance instNormPhysicalSubspace : Norm T.PhysicalSubspace where
  norm := T.energyDensityNorm

theorem physicalSubspaceNormedCore : NormedSpace.Core ℝ T.PhysicalSubspace where
  norm_nonneg := T.energyDensityNorm_nonneg
  norm_smul c H := by
    change T.energyDensityNorm (c • H) = ‖c‖ * T.energyDensityNorm H
    rw [T.energyDensityNorm_smul, Real.norm_eq_abs]
  norm_triangle := T.energyDensityNorm_add_le
  norm_eq_zero_iff := T.energyDensityNorm_eq_zero_iff

/-- Canonical `NormedAddCommGroup` structure on `𝒱_phys` induced by the energy-density norm
`‖H‖ = lim_{n → ∞} ‖H_n‖_∞ / |Λ_n|` (`Section 2.1`, eq. 731). -/
noncomputable instance instNormedAddCommGroupPhysicalSubspace :
    NormedAddCommGroup T.PhysicalSubspace :=
  NormedAddCommGroup.ofCore T.physicalSubspaceNormedCore

/-- Canonical `NormedSpace ℝ` structure on `𝒱_phys` (`Section 2.1`, eq. 731). -/
noncomputable instance instNormedSpacePhysicalSubspace :
    NormedSpace ℝ T.PhysicalSubspace :=
  NormedSpace.ofCore T.physicalSubspaceNormedCore

@[simp]
theorem norm_physicalSubspace_eq (H : T.PhysicalSubspace) :
    ‖H‖ = T.energyDensityNorm H := rfl

/-- **Theorem 2.7 (`Thm3`, Lipschitz bound)**: the inverse-limit RGT `R : 𝒱_phys → 𝒱_phys` is
Lipschitz continuous with constant `b`: `‖R G - R H‖ ≤ b ‖G - H‖` (`main.tex`, lines 734–748). -/
theorem theorem_2_7_lipschitz :
    LipschitzWith (T.b : ℝ≥0) T.limitRGT := by
  refine LipschitzWith.of_dist_le_mul fun G H ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_natCast]
  change T.energyDensityNorm (T.limitRGT G - T.limitRGT H) ≤ (T.b : ℝ) * ‖G - H‖
  refine ciSup_le fun m ↦ ?_
  dsimp [levelEnergyDensity]
  rw [div_le_iff₀ (T.vol_cast_pos m)]
  have happrox : ∀ d : ℕ,
      configSupNorm (T.rgtApproxSeq G.1 m d - T.rgtApproxSeq H.1 m d) ≤
        (T.b : ℝ) * ‖G - H‖ * (T.vol m : ℝ) := by
    intro d
    dsimp [rgtApproxSeq]
    rw [← T.normProj_sub]
    have hproj := T.configSupNorm_normProj_le (Nat.le_add_right m d)
      (T.levelRGT (m + d) (G.1.level (m + d + 1)) -
        T.levelRGT (m + d) (H.1.level (m + d + 1)))
    have hsub : m + d - m = d := by omega
    rw [hsub] at hproj
    have hlip := lemma_2_3 T.rule (T.block (m + d))
      (G.1.level (m + d + 1)) (H.1.level (m + d + 1))
    have hnorm := T.configSupNorm_level_le_vol_mul_energyDensityNorm (G - H) (m + d + 1)
    calc configSupNorm (T.normProj (Nat.le_add_right m d)
            (T.levelRGT (m + d) (G.1.level (m + d + 1)) -
              T.levelRGT (m + d) (H.1.level (m + d + 1))))
        ≤ ((T.b : ℝ) ^ d)⁻¹ * configSupNorm
            (fun s ↦ G.1.level (m + d + 1) s - H.1.level (m + d + 1) s) :=
          hproj.trans (mul_le_mul_of_nonneg_left hlip
            (inv_nonneg.mpr (pow_nonneg T.b_cast_pos.le d)))
      _ ≤ ((T.b : ℝ) ^ d)⁻¹ * ((T.vol (m + d + 1) : ℝ) * ‖G - H‖) :=
          mul_le_mul_of_nonneg_left hnorm
            (inv_nonneg.mpr (pow_nonneg T.b_cast_pos.le d))
      _ = (T.b : ℝ) * ‖G - H‖ * (T.vol m : ℝ) := by
          rw [T.vol_cast_eq_pow_mul (m + d + 1), T.vol_cast_eq_pow_mul m, pow_add, pow_add]
          have hb1 : (T.b : ℝ) ^ d ≠ 0 := pow_ne_zero _ T.b_cast_ne_zero
          field_simp [hb1]
  rw [configSupNorm_eq_norm]
  have htend : Tendsto (fun d : ℕ ↦ ‖T.rgtApproxSeq G.1 m d - T.rgtApproxSeq H.1 m d‖)
      atTop (𝓝 ‖(T.limitRGT G).1.level m - (T.limitRGT H).1.level m‖) :=
    ((T.tendsto_rgtApproxSeq_limitRGT G m).sub (T.tendsto_rgtApproxSeq_limitRGT H m)).norm
  exact le_of_tendsto htend (Eventually.of_forall fun d ↦ by
    rw [← configSupNorm_eq_norm]
    exact happrox d)

/-- **Theorem 2.7 (`Thm3`)**: the inverse-limit renormalization group transformation
`R : 𝒱_phys → 𝒱_phys` is continuous with respect to the energy-density norm `‖·‖`. -/
theorem theorem_2_7 : Continuous T.limitRGT :=
  T.theorem_2_7_lipschitz.continuous

end CoveringRGTTower

end CoveringRGTTower

end Papers.arxiv_2609_18356
