module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sungkon Chang, "Generalized Zeckendorf
   expansions of the 2nd order", arXiv:2609.06795, https://arxiv.org/abs/2609.06795. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_06795.CircuitRoots

/-!
# Finite Prefix Classification of Non-Unique Expansions (`V`, `V_ε`, and Algorithm)

This module completes Section 4.3 of Sungkon Chang, "Generalized Zeckendorf expansions of the
2nd order" (`arXiv:2609.06795`):

* Circuit prefix classification when `h ≤ g` (`def:V-circuits`, `prop:V-circuit`).
* Short and long chains, chain roots, and chain suffix-invariance when `g ≤ h - 1`
  (`def:chains`, `lem:long-short-chains`, `lem:chain-roots`).
* Chain prefix classification when `g ≤ h - 1` (`def:V-chains`, `prop:V-chain`).
* Tail-indexed collision families `V_ε` and the finite termination / completeness proof for
  Algorithm `alg:steps` (`def:V-ep`, `alg:steps`).
* Unified finite prefix set `vPrefixFinset g h G : Finset (List ℕ)` representing `V` across all
  `(g, h)` with unique prefix decomposition and `vPrefixFinset = ∅ ↔ HasUniqueExpansion`.

## Main declarations

* `Papers.arxiv_2609_06795.HasCollision`: existence of `δ ∈ E g h` with `ε < δ` and
  `evalSeq G ε = evalSeq G δ`.
* `Papers.arxiv_2609_06795.IsVCircuitForm`, `Papers.arxiv_2609_06795.VCircuitSet`,
  `Papers.arxiv_2609_06795.collision_iff_vCircuit`: `def:V-circuits` and `prop:V-circuit`.
* `Papers.arxiv_2609_06795.shortChain_iterate_eq`,
  `Papers.arxiv_2609_06795.longChain_iterate_eq`, `Papers.arxiv_2609_06795.chainRoot`,
  `Papers.arxiv_2609_06795.chainRoot_spec`,
  `Papers.arxiv_2609_06795.chain_roots_invariance`: `def:chains`, `lem:long-short-chains`, and
  `lem:chain-roots`.
* `Papers.arxiv_2609_06795.IsVChainForm`, `Papers.arxiv_2609_06795.VChainSet`,
  `Papers.arxiv_2609_06795.collision_iff_vChain`: `def:V-chains` and `prop:V-chain`.
* `Papers.arxiv_2609_06795.VEpSet`, `Papers.arxiv_2609_06795.algoVEpFinset`,
  `Papers.arxiv_2609_06795.coe_algoVEpFinset_eq_vEpSet`: `def:V-ep` and `alg:steps`.
* `Papers.arxiv_2609_06795.vPrefixFinset`,
  `Papers.arxiv_2609_06795.hasCollision_iff_exists_vPrefixFinset`,
  `Papers.arxiv_2609_06795.vPrefixFinset_prepend_inj`,
  `Papers.arxiv_2609_06795.vPrefixFinset_eq_empty_iff`: unified finite `V` API for Section 5.

## Source correspondence

* `Zec-Expansions-2nd-Order-6-arXiv.tex` (`arXiv:2609.06795`):
  * `def:V-circuits` (`IsVCircuitForm`, `VCircuitSet`)
  * `prop:V-circuit` (`collision_iff_vCircuit`)
  * `def:chains` (`chainRoot`, `chainRoot_spec`)
  * `lem:long-short-chains` (`shortChain_iterate_eq`, `longChain_iterate_eq`)
  * `lem:chain-roots` (`chain_roots_invariance`)
  * `def:V-chains` (`IsVChainForm`, `VChainSet`)
  * `prop:V-chain` (`collision_iff_vChain`)
  * `def:V-ep`, `alg:steps` (`VEpSet`, `algoVEpFinset`, `coe_algoVEpFinset_eq_vEpSet`)

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2609_06795

/-! ### Non-trivial collision predicate and canonical `pathOfIterateLubEo` extraction -/

/-- A tuple `ε` has a strict upward evaluation collision in `E g h` with respect to `G` if there
exists `δ ∈ E g h` with `toColex ε < toColex δ` and `evalSeq G ε = evalSeq G δ`. -/
def HasCollision (g h : ℕ) (G : ℕ → ℕ) (ε : ℕ →₀ ℕ) : Prop :=
  ∃ δ ∈ E g h, toColex ε < toColex δ ∧ evalSeq G ε = evalSeq G δ

/-- Unfolding characterization of `HasCollision`. -/
theorem hasCollision_def (g h : ℕ) (G : ℕ → ℕ) (ε : ℕ →₀ ℕ) :
    HasCollision g h G ε ↔ ∃ δ ∈ E g h, toColex ε < toColex δ ∧ evalSeq G ε = evalSeq G δ := by
  rfl

/-- `G` has the unique expansion property on `E g h` iff no `ε ∈ E g h` satisfies
`HasCollision g h G ε`. -/
theorem hasUniqueExpansion_iff_forall_not_hasCollision {g h : ℕ} {G : ℕ → ℕ} :
    HasUniqueExpansion g h G ↔ ∀ ε ∈ E g h, ¬ HasCollision g h G ε := by
  rw [hasUniqueExpansion_def]
  constructor
  · intro hinj ε hε ⟨δ, hδ, hlt, heq⟩
    exact hlt.ne (congrArg toColex (hinj hε hδ heq))
  · intro hno ε hε δ hδ heq
    by_contra hne
    rcases lt_or_gt_of_ne (fun hc ↦ hne (toColex.injective hc)) with hlt | hgt
    · exact hno ε hε ⟨δ, hδ, hlt, heq⟩
    · exact hno δ hδ ⟨ε, hε, hgt, heq.symm⟩

/-- Additivity of `countG2` across concatenated `lub (Eo g h)` iterate segments. -/
theorem pathOfIterateLubEo_add_countG2 {g h : ℕ} (hg : 0 < g) (hh : 0 < h)
    {ε : ℕ →₀ ℕ} (hε : ε ∈ Eo g h) (a b : ℕ) :
    countG2 (pathOfIterateLubEo hg hh hε (a + b)) =
      countG2 (pathOfIterateLubEo hg hh hε a) +
        countG2 (pathOfIterateLubEo hg hh (iterate_lub_eo_mem hg hh hε a) b) := by
  have h1 := countG2_pathOfIterateLubEo_eq hg hh hε (a + b)
  have h2 := countG2_pathOfIterateLubEo_eq hg hh hε a
  have h3 := countG2_pathOfIterateLubEo_eq hg hh (iterate_lub_eo_mem hg hh hε a) b
  have hit : (lub (Eo g h))^[a + b] ε = (lub (Eo g h))^[b] ((lub (Eo g h))^[a] ε) := by
    rw [Nat.add_comm a b, Function.iterate_add_apply]
  have hev_eq : evalSeq (recSeq g h 0 1) ((lub (Eo g h))^[a + b] ε) =
      evalSeq (recSeq g h 0 1) ((lub (Eo g h))^[b] ((lub (Eo g h))^[a] ε)) :=
    congrArg _ hit
  rw [hev_eq, h3, h2] at h1
  omega

private theorem toColex_single_zero_add_lt_of_eo {τ₁ τ₂ : ℕ →₀ ℕ}
    (h1 : τ₁ 0 = 0) (h2 : τ₂ 0 = 0) (hlt : toColex τ₁ < toColex τ₂) (s t : ℕ) :
    toColex (Finsupp.single 0 s + τ₁) < toColex (Finsupp.single 0 t + τ₂) := by
  rcases toColex_lt_iff.mp hlt with ⟨m, hm, hgt⟩
  rcases m with _ | m
  · omega
  · refine toColex_lt_iff.mpr ⟨m + 1, by simpa using hm, fun k hk ↦ ?_⟩
    rcases k with _ | k
    · omega
    · simpa using hgt (k + 1) hk

private theorem tailTuple_single_zero_add_of_eo {τ : ℕ →₀ ℕ} (s : ℕ) :
    tailTuple (Finsupp.single 0 s + τ) = tailTuple τ := by
  ext k
  cases k <;> simp

private theorem evalSeq_single_zero_add_of_eo (G : ℕ → ℕ) {τ : ℕ →₀ ℕ} (s : ℕ) :
    evalSeq G (Finsupp.single 0 s + τ) = s * G 0 + evalSeq G τ := by
  rw [evalSeq_add, evalSeq_single]

private theorem evalSeq_decomp_tailTuple (G : ℕ → ℕ) (ε : ℕ →₀ ℕ) :
    evalSeq G ε = ε 0 * G 0 + evalSeq G (tailTuple ε) := by
  conv_lhs => rw [← headTuple_add_tailTuple ε, evalSeq_add, headTuple_def, evalSeq_single]

private theorem count_cast_gammaPath {g h : ℕ} {u u' v v' : ℕ × ℕ}
    (hu : u = u') (hv : v = v') (γ : GammaPath g h u v) :
    ∃ γ' : GammaPath g h u' v',
      countG2 γ' = countG2 γ ∧ countHG1 γ' = countHG1 γ ∧
      ∀ G, pathWeight g h G γ' = pathWeight g h G γ := by
  subst hu; subst hv; exact ⟨γ, rfl, rfl, fun _ ↦ rfl⟩

private theorem toColex_lt_iterate_lub_eo_pos {g h : ℕ} (hg : 0 < g) (hh : 0 < h)
    (τ : ℕ →₀ ℕ) {n : ℕ} (hn : 0 < n) :
    toColex τ < toColex ((lub (Eo g h))^[n] τ) := by
  induction hn with
  | refl => simpa using lt_lub_eo hg hh τ
  | @step m _ ih => rw [Function.iterate_succ_apply']; exact lt_trans ih (lt_lub_eo hg hh _)

private theorem collision_pathOfIterateLubEo_spec {g h : ℕ} (hg : 0 < g) (hh : 0 < h)
    {G : ℕ → ℕ} (hG : InHClass g h G) {ε δ : ℕ →₀ ℕ} (hε : ε ∈ E g h) (hδ : δ ∈ E g h)
    (hlt : toColex ε < toColex δ) (heq : evalSeq G ε = evalSeq G δ) :
    ∃ n : ℕ, 0 < n ∧
      (lub (Eo g h))^[n] (tailTuple ε) = tailTuple δ ∧
      δ 0 < ε 0 ∧
      0 < countG2 (pathOfIterateLubEo hg hh (tailTuple_mem_eo hε) n) ∧
      (ε 0 - δ 0) * G 0 =
        pathWeight g h G (pathOfIterateLubEo hg hh (tailTuple_mem_eo hε) n) ∧
      (h ≤ g → countHG1 (pathOfIterateLubEo hg hh (tailTuple_mem_eo hε) n) < g) ∧
      (g ≤ h - 1 → countHG1 (pathOfIterateLubEo hg hh (tailTuple_mem_eo hε) n) = 0) := by
  rcases inHClass_def.mp hG with ⟨hGpos, hGrec, _, _⟩
  obtain ⟨hεt, hδt, htlt, h0lt, hdiff, _⟩ := split_of_evalSeq_eq hg hh hGpos hGrec hε hδ hlt heq
  obtain ⟨n, hn_pos, hn_eq⟩ := exists_iterate_lub_eo_eq_of_lt hg hh hεt hδt htlt
  let γ₀ := pathOfIterateLubEo hg hh (tailTuple_mem_eo hε) n
  have hev := evalSeq_iterate_lub_eo hg hh hGrec (tailTuple_mem_eo hε) n
  have hev' : evalSeq G (tailTuple δ) = evalSeq G (tailTuple ε) + pathWeight g h G γ₀ := by
    conv_lhs => rw [← hn_eq]; exact hev
  have hw_eval : pathWeight g h G γ₀ = evalSeq G (tailTuple δ) - evalSeq G (tailTuple ε) := by
    omega
  have hd_eq : (ε 0 - δ 0) * G 0 = pathWeight g h G γ₀ := hdiff.trans hw_eval.symm
  have hm_pos : 0 < countG2 γ₀ := by
    by_contra hm0
    have hm_z : countG2 γ₀ = 0 := by omega
    obtain ⟨m, rfl⟩ : ∃ m, n = 1 + m := ⟨n - 1, by omega⟩
    have hadd_g2 := pathOfIterateLubEo_add_countG2 hg hh (tailTuple_mem_eo hε) 1 m
    have hstep1 := counts_pathOfIterateLubEo_succ hg hh (tailTuple_mem_eo hε) 0
    have hEm0 : shiftLeft (tailTuple ε) ∈ Em g h := by
      by_contra hNotEm
      obtain ⟨hg2_1, _⟩ := hstep1.2 (by simpa using hNotEm)
      rw [countG2_pathOfIterateLubEo_zero hg hh (tailTuple_mem_eo hε)] at hg2_1
      dsimp only [γ₀] at hm_z
      rw [hadd_g2, hg2_1] at hm_z
      omega
    have h1_eq_g : ε 1 = g := by
      rcases mem_em_def.mp hEm0 with ⟨_, _, h0, _⟩
      simpa [shiftLeft_apply] using h0
    have hlen_eq : 1 + m = countG2 γ₀ + countHG1 γ₀ := by
      rw [← pathLength_eq_countG2_add_countHG1, pathLength_pathOfIterateLubEo]
    have hcnt_pos : 1 ≤ countHG1 γ₀ := by omega
    have hw_val : pathWeight g h G γ₀ = h * countHG1 γ₀ * G 0 := by
      rw [pathWeight_eq, hm_z, zero_mul, zero_add]
    have hsub_ge : h ≤ ε 0 - δ 0 := by
      have hmul_eq : ε 0 - δ 0 = h * countHG1 γ₀ :=
        mul_right_cancel₀ (hGpos 0).ne' (hd_eq.trans hw_val)
      have := Nat.le_mul_of_pos_right h hcnt_pos
      omega
    have hε0_ge : h ≤ ε 0 := by omega
    by_cases hle : h ≤ g
    · rcases e_cases_left hε with hEp | ⟨w, hw, rfl⟩
      · rcases ep_cases_left hEp with rfl | ⟨_, _, w, hw, rfl⟩ | ⟨c, hc, _, _, rfl⟩
        · simp at h1_eq_g; omega
        · have hw0 : w 0 < g := by
            rcases ep_cases_left hw with rfl | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;>
              simp <;> omega
          simp at h1_eq_g; omega
        · simp at hε0_ge; omega
      · have hw0 : w 0 < g := by
          rcases ep_cases_left hw with rfl | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;>
            simp <;> omega
        simp at h1_eq_g; omega
    · have hb0 := mem_nnb_iff.mp (mem_e_mem_nnb hε) 0
      rw [baseBound_def] at hb0
      omega
  have hp_src : pair23 (tailTuple ε) = pair23 ε := by simp [pair23_apply]
  have hp_dst : pair23 ((lub (Eo g h))^[n] (tailTuple ε)) = pair23 δ := by
    rw [hn_eq]; simp [pair23_apply]
  obtain ⟨γ_cast, hcnt_g2_eq, hcnt_hg1_eq, hwt_eq⟩ := count_cast_gammaPath hp_src hp_dst γ₀
  have hgb := gamma_length_bounds hg hh hG hε hδ hlt heq
    (hcnt_g2_eq.symm ▸ hm_pos) ((hwt_eq G).trans hw_eval)
  exact ⟨n, hn_pos, hn_eq, h0lt, hm_pos, hd_eq,
    fun hle ↦ hcnt_hg1_eq ▸ hgb.1 hle, fun hle ↦ hcnt_hg1_eq ▸ hgb.2 hle⟩

private theorem hasCollision_of_step_witness {g h : ℕ} (hg : 0 < g) (hh : 0 < h)
    {G : ℕ → ℕ} (hG : InHClass g h G) {ε : ℕ →₀ ℕ} (hε : ε ∈ E g h)
    {n t : ℕ} (hn : 0 < n) (ht_lt : t < ε 0)
    (hδ_mem : Finsupp.single 0 t + (lub (Eo g h))^[n] (tailTuple ε) ∈ E g h)
    (hwt : (ε 0 - t) * G 0 =
      pathWeight g h G (pathOfIterateLubEo hg hh (tailTuple_mem_eo hε) n)) :
    HasCollision g h G ε := by
  rcases inHClass_def.mp hG with ⟨_, hGrec, _, _⟩
  let τ := (lub (Eo g h))^[n] (tailTuple ε)
  have hτ_eo : τ ∈ Eo g h := iterate_lub_eo_mem hg hh (tailTuple_mem_eo hε) n
  let δ := Finsupp.single 0 t + τ
  have htlt : toColex (tailTuple ε) < toColex τ :=
    toColex_lt_iterate_lub_eo_pos hg hh (tailTuple ε) hn
  have hlt : toColex ε < toColex δ := by
    have hε_eq : ε = Finsupp.single 0 (ε 0) + tailTuple ε := by
      rw [← headTuple_def, headTuple_add_tailTuple]
    rw [hε_eq]
    exact toColex_single_zero_add_lt_of_eo (tailTuple_zero_apply ε) (mem_eo_iff.mp hτ_eo).2
      htlt (ε 0) t
  have hev_it := evalSeq_iterate_lub_eo hg hh hGrec (tailTuple_mem_eo hε) n
  have hev_δ : evalSeq G δ = t * G 0 + evalSeq G τ := evalSeq_single_zero_add_of_eo G t
  have hev_ε : evalSeq G ε = ε 0 * G 0 + evalSeq G (tailTuple ε) := evalSeq_decomp_tailTuple G ε
  have hmul : t * G 0 + (ε 0 - t) * G 0 = ε 0 * G 0 := by
    rw [← Nat.add_mul, Nat.add_sub_of_le ht_lt.le]
  refine ⟨δ, hδ_mem, hlt, ?_⟩
  rw [hev_ε, hev_δ]; dsimp [τ]; rw [hev_it, ← hwt]
  omega

/-! ### Circuit prefix classification (`h ≤ g`: `def:V-circuits`, `prop:V-circuit`) -/

/-- Prefix list shape in `eq:V-forms` (`def:V-circuits`): either `[a, b, c] ++ u` where
`IsEList g h [a, b, c]` and `IsSemiProperBlock g h u`, or `[a, b, c, g]` where
`IsEList g h [a, b]`, `c < h`, and `0 < g`. -/
def IsVCircuitForm (g h : ℕ) (v : List ℕ) : Prop :=
  (∃ a b c : ℕ, ∃ u : List ℕ,
    IsEList g h [a, b, c] ∧ IsSemiProperBlock g h u ∧ v = [a, b, c] ++ u) ∨
  (∃ a b c : ℕ, IsEList g h [a, b] ∧ c < h ∧ 0 < g ∧ v = [a, b, c, g])

/-- Unfolding characterization of `IsVCircuitForm`. -/
theorem isVCircuitForm_def (g h : ℕ) (v : List ℕ) :
    IsVCircuitForm g h v ↔
      (∃ a b c : ℕ, ∃ u : List ℕ,
        IsEList g h [a, b, c] ∧ IsSemiProperBlock g h u ∧ v = [a, b, c] ++ u) ∨
      (∃ a b c : ℕ, IsEList g h [a, b] ∧ c < h ∧ 0 < g ∧ v = [a, b, c, g]) := by
  rfl

private theorem isEpList_concat_block {g h : ℕ} {l u : List ℕ}
    (hl : IsEpList g h l) (hu : IsSemiProperBlock g h u) : IsEpList g h (l ++ u) := by
  rcases (isSemiProperBlock_def g h u).mp hu with ⟨_, _, ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩⟩
  · exact .snoc_single hl hc
  · exact .snoc_pair hl hc

private theorem isEList_concat_block {g h : ℕ} {l u : List ℕ}
    (hl : IsEList g h l) (hu : IsSemiProperBlock g h u) : IsEList g h (l ++ u) := by
  rw [isEList_def] at hl ⊢
  rcases hl with hEp | ⟨l', rfl, hl'⟩
  · exact .inl (isEpList_concat_block hEp hu)
  · exact .inr ⟨l' ++ u, rfl, isEpList_concat_block hl' hu⟩

/-- Every list in `IsVCircuitForm g h v` satisfies `IsEList g h v` and `4 ≤ v.length ≤ 5`. -/
theorem isVCircuitForm_props {g h : ℕ} {v : List ℕ} (hv : IsVCircuitForm g h v) :
    IsEList g h v ∧ 4 ≤ v.length ∧ v.length ≤ 5 := by
  rcases hv with ⟨a, b, c, u, habc, hu, rfl⟩ | ⟨a, b, c, hab, hc, hg, rfl⟩
  · refine ⟨isEList_concat_block habc hu, ?_⟩
    rcases (isSemiProperBlock_def g h u).mp hu with ⟨_, _, ⟨d, _, rfl⟩ | ⟨d, _, rfl⟩⟩ <;> simp
  · refine ⟨?_, by simp⟩
    have hcg : IsSemiProperBlock g h [c, g] :=
      (isSemiProperBlock_def g h [c, g]).mpr ⟨hg, by omega, .inr ⟨c, hc, rfl⟩⟩
    exact isEList_concat_block hab hcg

private theorem ep_head_lt_g_of_shift_ep {g h : ℕ} (hg : 0 < g)
    {v : ℕ →₀ ℕ} (hv : v ∈ Ep g h) (hsh : shiftLeft v ∈ Ep g h) : v 0 < g := by
  rcases ep_cases_left hv with rfl | ⟨c, hc, _, _, rfl⟩ | ⟨c, _, w, hw, heq⟩
  · simpa using hg
  · simpa using hc
  · exfalso
    have hsh_em : shiftLeft v = prependList [g] w := by
      simpa only [shiftLeft_prependList_cons, prependList_nil] using congrArg shiftLeft heq
    exact Set.disjoint_left.mp (ep_disjoint_em g h) hsh (hsh_em ▸ prependList_mem_em hw)

private theorem ep_prefix2_of_shift2_ep {g h : ℕ} (hg : 0 < g)
    {η : ℕ →₀ ℕ} (hη : η ∈ Ep g h) (hsh2 : shiftLeft (shiftLeft η) ∈ Ep g h) :
    IsEpList g h [η 0, η 1] := by
  rcases ep_cases_left hη with rfl | ⟨a, ha, v, hv, rfl⟩ | ⟨a, ha, v, _, rfl⟩
  · simp only [Finsupp.coe_zero, Pi.zero_apply]
    exact isEpList_cons_single hg (isEpList_cons_single hg .nil)
  · have hv0 : v 0 < g := ep_head_lt_g_of_shift_ep hg hv (by simpa using hsh2)
    have h0 : (prependList [a] v) 0 = a := by simp
    have h1 : (prependList [a] v) 1 = v 0 := by simp
    rw [h0, h1]
    exact isEpList_cons_single ha (isEpList_cons_single hv0 .nil)
  · have h0 : (prependList [a, g] v) 0 = a := by simp
    have h1 : (prependList [a, g] v) 1 = g := by simp
    rw [h0, h1]
    exact isEpList_cons_pair ha .nil

private theorem e_prefix2_of_shift2_ep {g h : ℕ} (hg : 0 < g)
    {ε : ℕ →₀ ℕ} (hε : ε ∈ E g h) (hsh2 : shiftLeft (shiftLeft ε) ∈ Ep g h) :
    IsEList g h [ε 0, ε 1] := by
  rcases e_cases_left hε with hEp | ⟨η, hη, rfl⟩
  · exact (isEList_def g h _).mpr (.inl (ep_prefix2_of_shift2_ep hg hEp hsh2))
  · have hη0 : η 0 < g := ep_head_lt_g_of_shift_ep hg hη (by simpa using hsh2)
    have h0 : (prependList [g] η) 0 = g := by simp
    have h1 : (prependList [g] η) 1 = η 0 := by simp
    rw [h0, h1]
    exact (isEList_def g h _).mpr (.inr ⟨[η 0], rfl, isEpList_cons_single hη0 .nil⟩)

private theorem e_prefix3_of_shift3_ep {g h : ℕ} (hg : 0 < g)
    {ε : ℕ →₀ ℕ} (hε : ε ∈ E g h) (hsh3 : shiftLeft (shiftLeft (shiftLeft ε)) ∈ Ep g h) :
    IsEList g h [ε 0, ε 1, ε 2] := by
  rcases e_cases_left hε with hEp | ⟨η, hη, rfl⟩
  · rcases ep_cases_left hEp with rfl | ⟨a, ha, η, hη, rfl⟩ | ⟨a, ha, η, hη, rfl⟩
    · simp only [Finsupp.coe_zero, Pi.zero_apply]
      exact (isEList_def g h _).mpr (.inl
        (isEpList_cons_single hg (isEpList_cons_single hg (isEpList_cons_single hg .nil))))
    · have hp2 : IsEpList g h [η 0, η 1] := ep_prefix2_of_shift2_ep hg hη (by simpa using hsh3)
      have h0 : (prependList [a] η) 0 = a := by simp
      have h1 : (prependList [a] η) 1 = η 0 := by simp
      have h2 : (prependList [a] η) 2 = η 1 := by simp
      rw [h0, h1, h2]
      exact (isEList_def g h _).mpr (.inl (isEpList_cons_single ha hp2))
    · have hη0 : η 0 < g := ep_head_lt_g_of_shift_ep hg hη (by simpa using hsh3)
      have h0 : (prependList [a, g] η) 0 = a := by simp
      have h1 : (prependList [a, g] η) 1 = g := by simp
      have h2 : (prependList [a, g] η) 2 = η 0 := by simp
      rw [h0, h1, h2]
      exact (isEList_def g h _).mpr (.inl
        (isEpList_cons_pair ha (isEpList_cons_single hη0 .nil)))
  · have hp2 : IsEpList g h [η 0, η 1] := ep_prefix2_of_shift2_ep hg hη (by simpa using hsh3)
    have h0 : (prependList [g] η) 0 = g := by simp
    have h1 : (prependList [g] η) 1 = η 0 := by simp
    have h2 : (prependList [g] η) 2 = η 1 := by simp
    rw [h0, h1, h2]
    exact (isEList_def g h _).mpr (.inr ⟨[η 0, η 1], rfl, hp2⟩)

/-- Every `ε ∈ E g h` (`0 < g`, `0 < h`) decomposes as `prependList v w` with
`IsVCircuitForm g h v` and `w ∈ Ep g h`. -/
theorem e_decomp_vCircuitForm {g h : ℕ} (hg : 0 < g) (hh : 0 < h)
    {ε : ℕ →₀ ℕ} (hε : ε ∈ E g h) :
    ∃ v : List ℕ, IsVCircuitForm g h v ∧ ∃ w ∈ Ep g h, ε = prependList v w := by
  let s₂ := shiftLeft (shiftLeft ε)
  let s₃ := shiftLeft s₂
  have hs2 : s₂ ∈ E g h := shiftLeft_mem_e (shiftLeft_mem_e hε)
  have hs3 : s₃ ∈ E g h := shiftLeft_mem_e hs2
  have hε_eq : ε = prependList [ε 0, ε 1, ε 2] s₃ := by
    ext k; rcases k with _ | _ | _ | k <;> simp [s₃, s₂, shiftLeft_apply]
  rcases e_cases_left hs3 with hs3_ep | ⟨w, hw, hs3_eq⟩
  · have hu_split : ∃ u, IsSemiProperBlock g h u ∧ ∃ w ∈ Ep g h, s₃ = prependList u w := by
      rcases ep_cases_left hs3_ep with h0 | ⟨d, hd, w, hw, heq⟩ | ⟨d, hd, w, hw, heq⟩
      · refine ⟨[0], (isSemiProperBlock_def g h [0]).mpr ⟨hg, hh, .inl ⟨0, hg, rfl⟩⟩,
          0, zero_mem_ep hg hh, ?_⟩
        rw [h0]; ext k; cases k <;> simp
      · exact ⟨[d], (isSemiProperBlock_def g h [d]).mpr ⟨hg, hh, .inl ⟨d, hd, rfl⟩⟩,
          w, hw, heq⟩
      · exact ⟨[d, g], (isSemiProperBlock_def g h [d, g]).mpr ⟨hg, hh, .inr ⟨d, hd, rfl⟩⟩,
          w, hw, heq⟩
    rcases hu_split with ⟨u, hu, w, hw, hs3_eq⟩
    refine ⟨[ε 0, ε 1, ε 2] ++ u, .inl ⟨ε 0, ε 1, ε 2, u,
      e_prefix3_of_shift3_ep hg hε hs3_ep, hu, rfl⟩, w, hw, ?_⟩
    rw [prependList_append, ← hs3_eq, ← hε_eq]
  · have hs3_em : s₃ ∈ Em g h := hs3_eq ▸ prependList_mem_em hw
    have hs2_ep_and_lt : s₂ ∈ Ep g h ∧ ε 2 < h := by
      rcases e_cases_left hs2 with hs2_ep | ⟨v', hv', heq2⟩
      · refine ⟨hs2_ep, ?_⟩
        rcases ep_cases_left hs2_ep with h0 | ⟨_, _, v', hv', heq2⟩ | ⟨c, hc, _, _, heq2⟩
        · have h30_z : s₃ 0 = 0 := by simp [s₃, h0]
          have h30_g : s₃ 0 = g := by simp [hs3_eq]
          omega
        · have hv'_eq : s₃ = v' := by simp [s₃, heq2]
          exact absurd (hv'_eq ▸ hv') (Set.disjoint_right.mp (ep_disjoint_em g h) hs3_em)
        · have h2c : ε 2 = c := by simpa [s₂, shiftLeft_apply] using congrArg (· 0) heq2
          omega
      · have hv'_eq : s₃ = v' := by simp [s₃, heq2]
        exact absurd (hv'_eq ▸ hv') (Set.disjoint_right.mp (ep_disjoint_em g h) hs3_em)
    refine ⟨[ε 0, ε 1, ε 2, g], .inr ⟨ε 0, ε 1, ε 2,
      e_prefix2_of_shift2_ep hg hε hs2_ep_and_lt.1, hs2_ep_and_lt.2, hg, rfl⟩, w, hw, ?_⟩
    rw [show [ε 0, ε 1, ε 2, g] = [ε 0, ε 1, ε 2] ++ [g] from rfl,
      prependList_append, ← hs3_eq, ← hε_eq]

/-- Uniqueness of the `IsVCircuitForm` prefix decomposition `prependList v w` (`w ∈ Ep g h`). -/
theorem vCircuitForm_prepend_inj {g h : ℕ} {v₁ v₂ : List ℕ}
    (hv₁ : IsVCircuitForm g h v₁) (hv₂ : IsVCircuitForm g h v₂)
    {w₁ w₂ : ℕ →₀ ℕ} (hw₁ : w₁ ∈ Ep g h) (hw₂ : w₂ ∈ Ep g h)
    (heq : prependList v₁ w₁ = prependList v₂ w₂) : v₁ = v₂ ∧ w₁ = w₂ := by
  have hsh3 : ∀ a b c : ℕ, ∀ r : List ℕ, ∀ w : ℕ →₀ ℕ,
      shiftLeft (shiftLeft (shiftLeft (prependList ([a, b, c] ++ r) w))) = prependList r w := by
    intro a b c r w
    simp
  rcases hv₁ with ⟨a₁, b₁, c₁, u₁, _, hu₁, rfl⟩ | ⟨a₁, b₁, c₁, _, _, _, rfl⟩ <;>
    rcases hv₂ with ⟨a₂, b₂, c₂, u₂, _, hu₂, rfl⟩ | ⟨a₂, b₂, c₂, _, _, _, rfl⟩
  · have ha : a₁ = a₂ := by
      have h0 := congrArg (· 0) heq
      rcases (isSemiProperBlock_def g h u₁).mp hu₁ with ⟨_, _, ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩⟩ <;>
        rcases (isSemiProperBlock_def g h u₂).mp hu₂ with ⟨_, _, ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩⟩ <;>
        simpa using h0
    have hb : b₁ = b₂ := by
      have h1 := congrArg (· 1) heq
      rcases (isSemiProperBlock_def g h u₁).mp hu₁ with ⟨_, _, ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩⟩ <;>
        rcases (isSemiProperBlock_def g h u₂).mp hu₂ with ⟨_, _, ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩⟩ <;>
        simpa using h1
    have hc : c₁ = c₂ := by
      have h2 := congrArg (· 2) heq
      rcases (isSemiProperBlock_def g h u₁).mp hu₁ with ⟨_, _, ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩⟩ <;>
        rcases (isSemiProperBlock_def g h u₂).mp hu₂ with ⟨_, _, ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩⟩ <;>
        simpa using h2
    have hs3 : prependList u₁ w₁ = prependList u₂ w₂ := by
      simpa using congrArg (fun f ↦ shiftLeft (shiftLeft (shiftLeft f))) heq
    have huw : u₁ = u₂ ∧ w₁ = w₂ := by
      rcases (isSemiProperBlock_def g h u₁).mp hu₁ with ⟨_, _, ⟨d₁, _, rfl⟩ | ⟨d₁, _, rfl⟩⟩ <;>
        rcases (isSemiProperBlock_def g h u₂).mp hu₂ with ⟨_, _, ⟨d₂, _, rfl⟩ | ⟨d₂, _, rfl⟩⟩
      · have hd : d₁ = d₂ := by simpa using congrArg (· 0) hs3
        subst hd
        exact ⟨rfl, (prependList_inj_right [d₁]).mp hs3⟩
      · exfalso
        have hw1_em : w₁ = prependList [g] w₂ := by
          simpa only [shiftLeft_prependList_cons, prependList_nil] using congrArg shiftLeft hs3
        exact Set.disjoint_left.mp (ep_disjoint_em g h) hw₁ (hw1_em ▸ prependList_mem_em hw₂)
      · exfalso
        have hw2_em : prependList [g] w₁ = w₂ := by
          simpa only [shiftLeft_prependList_cons, prependList_nil] using congrArg shiftLeft hs3
        exact Set.disjoint_left.mp (ep_disjoint_em g h) hw₂ (hw2_em ▸ prependList_mem_em hw₁)
      · have hd : d₁ = d₂ := by simpa using congrArg (· 0) hs3
        subst hd
        exact ⟨rfl, (prependList_inj_right [d₁, g]).mp hs3⟩
    rw [ha, hb, hc, huw.1, huw.2]
    exact ⟨rfl, rfl⟩
  · exfalso
    have hs3 : prependList u₁ w₁ = prependList [g] w₂ := by
      simpa using congrArg (fun f ↦ shiftLeft (shiftLeft (shiftLeft f))) heq
    have hu1_ep : prependList u₁ w₁ ∈ Ep g h :=
      prependList_mem_ep (isEpList_concat_block .nil hu₁) hw₁
    exact Set.disjoint_left.mp (ep_disjoint_em g h) hu1_ep (hs3 ▸ prependList_mem_em hw₂)
  · exfalso
    have hs3 : prependList [g] w₁ = prependList u₂ w₂ := by
      simpa using congrArg (fun f ↦ shiftLeft (shiftLeft (shiftLeft f))) heq
    have hu2_ep : prependList u₂ w₂ ∈ Ep g h :=
      prependList_mem_ep (isEpList_concat_block .nil hu₂) hw₂
    exact Set.disjoint_left.mp (ep_disjoint_em g h) hu2_ep (hs3.symm ▸ prependList_mem_em hw₁)
  · have ha : a₁ = a₂ := by simpa using congrArg (· 0) heq
    have hb : b₁ = b₂ := by simpa using congrArg (· 1) heq
    have hc : c₁ = c₂ := by simpa using congrArg (· 2) heq
    rw [ha, hb, hc] at heq ⊢
    exact ⟨rfl, (prependList_inj_right [a₂, b₂, c₂, g]).mp heq⟩

private theorem vCircuit_collision_transfer {g h : ℕ} (hg : 0 < g) (hh : 0 < h) (hle : h ≤ g)
    {G : ℕ → ℕ} (hG : InHClass g h G) {v : List ℕ} (hv : IsVCircuitForm g h v)
    {w₁ w₂ : ℕ →₀ ℕ} (hw₁ : w₁ ∈ Ep g h) (hw₂ : w₂ ∈ Ep g h) :
    HasCollision g h G (prependList v w₁) → HasCollision g h G (prependList v w₂) := by
  intro ⟨δ₁, hδ₁, hlt₁, heq₁⟩
  have hvE : IsEList g h v := (isVCircuitForm_props hv).1
  let ε₁ := prependList v w₁
  let ε₂ := prependList v w₂
  have hε₁ : ε₁ ∈ E g h := prependList_mem_e_of_isEList hvE hw₁
  have hε₂ : ε₂ ∈ E g h := prependList_mem_e_of_isEList hvE hw₂
  obtain ⟨n, hn_pos, hn_eq, h0lt, _, hd_eq, hcnt_lt, _⟩ :=
    collision_pathOfIterateLubEo_spec hg hh hG hε₁ hδ₁ hlt₁ heq₁
  have hroot_setup : ∃ (u : List ℕ) (hu : IsSemiProperBlock g h u ∨ u = [g]) (s : ℕ),
      s < (if u = [g] then shortCircuitLen g h else longCircuitLen g h) ∧
      ε₁ 0 = ε₂ 0 ∧
      (lub (Eo g h))^[s] (prependList ([0, 0, 0] ++ u) w₁) = tailTuple ε₁ ∧
      (lub (Eo g h))^[s] (prependList ([0, 0, 0] ++ u) w₂) = tailTuple ε₂ := by
    rcases hv with ⟨a, b, c, u, _, hu, rfl⟩ | ⟨a, b, c, _, hc, _, rfl⟩
    · have hug : u ≠ [g] := by
        rintro rfl
        rcases (isSemiProperBlock_def g h [g]).mp hu with ⟨_, _, ⟨d, hd, h1⟩ | ⟨_, _, h2⟩⟩
        · have hgd : g = d := (List.cons.inj h1).1; omega
        · simp at h2
      have hcr₁ : circuitRoot (tailTuple ε₁) = prependList ([0, 0, 0] ++ u) w₁ := by
        rw [circuitRoot_def]
        have hsh : shiftLeft (shiftLeft (shiftLeft (tailTuple ε₁))) = prependList u w₁ := by
          ext k; simp [ε₁, tailTuple_def]
        rw [hsh, prependList_append]
      let s := b * 1 + c * (g + 1)
      have hs_it : ∀ (w : ℕ →₀ ℕ) (hw : w ∈ Ep g h),
          let ε := prependList ([a, b, c] ++ u) w
          (lub (Eo g h))^[s] (prependList ([0, 0, 0] ++ u) w) = tailTuple ε := fun w hw ↦ by
        intro ε
        have hε : ε ∈ E g h := prependList_mem_e_of_isEList hvE hw
        have hr_eo : prependList ([0, 0, 0] ++ u) w ∈ Eo g h :=
          root_mem_eo_of_block hg hh (.inl hu) hw
        rw [iterate_lub_eo_eq_iff_evalH hg hh hr_eo (tailTuple_mem_eo hε) s]
        have hsh_t : shiftLeft (tailTuple ε) = prependList [b, c] (prependList u w) := by
          ext k; rcases k with _ | _ | k <;> simp [ε, tailTuple_def]
        have hsh_r : shiftLeft (prependList ([0, 0, 0] ++ u) w) =
            prependList [0, 0] (prependList u w) := by
          rw [prependList_append, show [0, 0, 0] = 0 :: [0, 0] from rfl,
            shiftLeft_prependList_cons]
        rw [hsh_t, hsh_r, evalSeq_prependList _ [b, c], evalSeq_prependList _ [0, 0],
          evalSeq_eq_sum_range (ord_ofList_le [b, c]),
          evalSeq_eq_sum_range (ord_ofList_le [0, 0])]
        simp [Finset.sum_range_succ, HSeq_zero, HSeq_one, s]; ring
      have hs_lt : s < longCircuitLen g h := by
        rcases (circuitRoot_spec hg hh hle (tailTuple_mem_eo hε₁)).2.2.2.2 with
          ⟨u', hu', w', hw', hcr', s', hs'_lt, hs'_it⟩ | ⟨w', hw', hcr', _, _, _⟩
        · rw [hcr₁] at hcr'
          have hinj := (iterate_lub_eo_eq_iff_evalH hg hh
            (root_mem_eo_of_block hg hh (.inl hu) hw₁) (tailTuple_mem_eo hε₁) s).mp (hs_it w₁ hw₁)
          have hinj' := (iterate_lub_eo_eq_iff_evalH hg hh
            (root_mem_eo_of_block hg hh (.inl hu) hw₁) (tailTuple_mem_eo hε₁) s').mp
            (hcr₁ ▸ hs'_it)
          omega
        · exfalso
          rw [hcr₁] at hcr'
          have hs3 : prependList u w₁ = prependList [g] w' := by
            simpa using congrArg (fun f ↦ shiftLeft (shiftLeft (shiftLeft f))) hcr'
          exact Set.disjoint_left.mp (ep_disjoint_em g h)
            (prependList_mem_ep (isEpList_concat_block .nil hu) hw₁)
            (hs3 ▸ prependList_mem_em hw')
      have h0_eq : ε₁ 0 = ε₂ 0 := by
        rcases (isSemiProperBlock_def g h u).mp hu with ⟨_, _, ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩⟩ <;>
          simp [ε₁, ε₂]
      refine ⟨u, .inl hu, s, ?_, h0_eq, hs_it w₁ hw₁, hs_it w₂ hw₂⟩
      simp [hug, hs_lt]
    · let s := b * 1 + c * (g + 1)
      have hs_it : ∀ (w : ℕ →₀ ℕ) (hw : w ∈ Ep g h),
          let ε := prependList [a, b, c, g] w
          (lub (Eo g h))^[s] (prependList ([0, 0, 0] ++ [g]) w) = tailTuple ε := fun w hw ↦ by
        intro ε
        have hε : ε ∈ E g h := prependList_mem_e_of_isEList hvE hw
        have hr_eo : prependList ([0, 0, 0] ++ [g]) w ∈ Eo g h :=
          root_mem_eo_of_block hg hh (.inr rfl) hw
        rw [iterate_lub_eo_eq_iff_evalH hg hh hr_eo (tailTuple_mem_eo hε) s]
        let z := prependList [g] w
        have hsh_t : shiftLeft (tailTuple ε) = prependList [b, c] z := by
          ext k; rcases k with _ | _ | _ | k <;> simp [ε, z, tailTuple_def]
        have hsh_r : shiftLeft (prependList ([0, 0, 0] ++ [g]) w) = prependList [0, 0] z := by
          rw [prependList_append, show [0, 0, 0] = 0 :: [0, 0] from rfl,
            shiftLeft_prependList_cons]
        rw [hsh_t, hsh_r, evalSeq_prependList _ [b, c], evalSeq_prependList _ [0, 0],
          evalSeq_eq_sum_range (ord_ofList_le [b, c]),
          evalSeq_eq_sum_range (ord_ofList_le [0, 0])]
        simp [Finset.sum_range_succ, HSeq_zero, HSeq_one, s]; ring
      have hb_le : b ≤ g := by
        have := mem_nnb_iff.mp (mem_e_mem_nnb hε₁) 1
        rw [baseBound_def, max_eq_left (by omega)] at this
        have h1 : ε₁ 1 = b := by simp [ε₁]
        omega
      have hs_lt : s < shortCircuitLen g h := by
        rw [shortCircuitLen_def]; dsimp [s]; nlinarith
      refine ⟨[g], .inr rfl, s, by simp [hs_lt], by simp [ε₁, ε₂], hs_it w₁ hw₁, hs_it w₂ hw₂⟩
  rcases hroot_setup with ⟨u, hu, s, hs_lt, h0_eq, hs₁, hs₂⟩
  have hinv := circuit_roots_invariance hg hh hle hu hw₁ hw₂
  let r₁ := prependList ([0, 0, 0] ++ u) w₁
  let r₂ := prependList ([0, 0, 0] ++ u) w₂
  have hr₁_eo : r₁ ∈ Eo g h := root_mem_eo_of_block hg hh hu hw₁
  have hr₂_eo : r₂ ∈ Eo g h := root_mem_eo_of_block hg hh hu hw₂
  have hcnt_r₁_eq : countHG1 (pathOfIterateLubEo hg hh (iterate_lub_eo_mem hg hh hr₁_eo s) n) =
      countHG1 (pathOfIterateLubEo hg hh (tailTuple_mem_eo hε₁) n) := by
    have hmul₁ := mul_countHG1_pathOfIterateLubEo_eq hg hh (iterate_lub_eo_mem hg hh hr₁_eo s) n
    have hmul₂ := mul_countHG1_pathOfIterateLubEo_eq hg hh (tailTuple_mem_eo hε₁) n
    have hlhs : evalSeq (recSeq g h 1 0) ((lub (Eo g h))^[n] ((lub (Eo g h))^[s] r₁)) =
        evalSeq (recSeq g h 1 0) ((lub (Eo g h))^[n] (tailTuple ε₁)) :=
      congrArg (fun x ↦ evalSeq (recSeq g h 1 0) ((lub (Eo g h))^[n] x)) hs₁
    have hrhs : evalSeq (recSeq g h 1 0) ((lub (Eo g h))^[s] r₁) =
        evalSeq (recSeq g h 1 0) (tailTuple ε₁) := congrArg _ hs₁
    rw [hlhs, hrhs, hmul₂] at hmul₁
    exact Nat.eq_of_mul_eq_mul_left hh (by omega)
  have hsn_lt : s + n < circuitHorizon g h u :=
    hinv.2.2.2.2 s n hs_lt (hcnt_r₁_eq.trans_lt (hcnt_lt hle))
  have hs_le : s ≤ circuitHorizon g h u := by omega
  have hsn_le : s + n ≤ circuitHorizon g h u := hsn_lt.le
  have hδ₁_decomp : Finsupp.single 0 (δ₁ 0) + (lub (Eo g h))^[s + n] r₁ = δ₁ := by
    rw [Nat.add_comm s n, Function.iterate_add_apply, hs₁, hn_eq,
      ← headTuple_def, headTuple_add_tailTuple]
  have hδ₂_mem : Finsupp.single 0 (δ₁ 0) + (lub (Eo g h))^[n] (tailTuple ε₂) ∈ E g h := by
    have hit₂ : (lub (Eo g h))^[n] (tailTuple ε₂) = (lub (Eo g h))^[s + n] r₂ := by
      rw [Nat.add_comm s n, Function.iterate_add_apply, hs₂]
    rw [hit₂]
    exact ((hinv.2.2.1 (s + n) hsn_le).2.2.2 (δ₁ 0)).mp (hδ₁_decomp.symm ▸ hδ₁)
  have hwt_eq : pathWeight g h G (pathOfIterateLubEo hg hh (tailTuple_mem_eo hε₂) n) =
      pathWeight g h G (pathOfIterateLubEo hg hh (tailTuple_mem_eo hε₁) n) := by
    obtain ⟨hg2_s, hhg1_s⟩ := hinv.2.2.2.1 s hs_le
    obtain ⟨hg2_sn, hhg1_sn⟩ := hinv.2.2.2.1 (s + n) hsn_le
    have hadd_g2_1 := pathOfIterateLubEo_add_countG2 hg hh hr₁_eo s n
    have hadd_g2_2 := pathOfIterateLubEo_add_countG2 hg hh hr₂_eo s n
    have hadd_hg1_1 := pathOfIterateLubEo_add_counts hg hh hr₁_eo s n
    have hadd_hg1_2 := pathOfIterateLubEo_add_counts hg hh hr₂_eo s n
    have hg2_seg : ∀ (r : ℕ →₀ ℕ) (hr : r ∈ Eo g h) (ε : ℕ →₀ ℕ) (hε : ε ∈ E g h)
        (hs_eq : (lub (Eo g h))^[s] r = tailTuple ε),
        countG2 (pathOfIterateLubEo hg hh (iterate_lub_eo_mem hg hh hr s) n) =
          countG2 (pathOfIterateLubEo hg hh (tailTuple_mem_eo hε) n) := by
      intro r hr ε hε hs_eq
      have h1 := countG2_pathOfIterateLubEo_eq hg hh (iterate_lub_eo_mem hg hh hr s) n
      have h2 := countG2_pathOfIterateLubEo_eq hg hh (tailTuple_mem_eo hε) n
      have hl : evalSeq (recSeq g h 0 1) ((lub (Eo g h))^[n] ((lub (Eo g h))^[s] r)) =
          evalSeq (recSeq g h 0 1) ((lub (Eo g h))^[n] (tailTuple ε)) :=
        congrArg (fun x ↦ evalSeq (recSeq g h 0 1) ((lub (Eo g h))^[n] x)) hs_eq
      have hr' : evalSeq (recSeq g h 0 1) ((lub (Eo g h))^[s] r) =
          evalSeq (recSeq g h 0 1) (tailTuple ε) := congrArg _ hs_eq
      rw [hl, hr', h2] at h1; omega
    have hhg1_seg₂ : countHG1 (pathOfIterateLubEo hg hh (iterate_lub_eo_mem hg hh hr₂_eo s) n) =
        countHG1 (pathOfIterateLubEo hg hh (tailTuple_mem_eo hε₂) n) := by
      have hmul₁ := mul_countHG1_pathOfIterateLubEo_eq hg hh (iterate_lub_eo_mem hg hh hr₂_eo s) n
      have hmul₂ := mul_countHG1_pathOfIterateLubEo_eq hg hh (tailTuple_mem_eo hε₂) n
      have hl : evalSeq (recSeq g h 1 0) ((lub (Eo g h))^[n] ((lub (Eo g h))^[s] r₂)) =
          evalSeq (recSeq g h 1 0) ((lub (Eo g h))^[n] (tailTuple ε₂)) :=
        congrArg (fun x ↦ evalSeq (recSeq g h 1 0) ((lub (Eo g h))^[n] x)) hs₂
      have hr' : evalSeq (recSeq g h 1 0) ((lub (Eo g h))^[s] r₂) =
          evalSeq (recSeq g h 1 0) (tailTuple ε₂) := congrArg _ hs₂
      rw [hl, hr', hmul₂] at hmul₁
      exact Nat.eq_of_mul_eq_mul_left hh (by omega)
    have hg2_eq : countG2 (pathOfIterateLubEo hg hh (tailTuple_mem_eo hε₂) n) =
        countG2 (pathOfIterateLubEo hg hh (tailTuple_mem_eo hε₁) n) := by
      have hc1 := hg2_seg r₁ hr₁_eo ε₁ hε₁ hs₁
      have hc2 := hg2_seg r₂ hr₂_eo ε₂ hε₂ hs₂
      dsimp only [r₁, r₂] at hadd_g2_1 hadd_g2_2 hc1 hc2
      omega
    have hhg1_eq : countHG1 (pathOfIterateLubEo hg hh (tailTuple_mem_eo hε₂) n) =
        countHG1 (pathOfIterateLubEo hg hh (tailTuple_mem_eo hε₁) n) := by
      dsimp only [r₁, r₂] at hadd_hg1_1 hadd_hg1_2 hcnt_r₁_eq hhg1_seg₂
      omega
    rw [pathWeight_eq, pathWeight_eq, hg2_eq, hhg1_eq]
  exact hasCollision_of_step_witness hg hh hG hε₂ hn_pos (h0_eq ▸ h0lt) hδ₂_mem
    (by rw [← h0_eq, hd_eq, hwt_eq])

/-- `def:V-circuits`: the set `V` of finite prefix lists `v` of the form `eq:V-forms`
(`IsVCircuitForm g h v`) such that `ofList v` collides with a strictly larger tuple in `E g h`. -/
def VCircuitSet (g h : ℕ) (G : ℕ → ℕ) : Set (List ℕ) :=
  {v | IsVCircuitForm g h v ∧ HasCollision g h G (ofList v)}

/-- Membership characterization for `VCircuitSet`. -/
@[simp]
theorem mem_vCircuitSet_iff {g h : ℕ} {G : ℕ → ℕ} {v : List ℕ} :
    v ∈ VCircuitSet g h G ↔ IsVCircuitForm g h v ∧ HasCollision g h G (ofList v) := by
  rfl

/-- `prop:V-circuit`: when `h ≤ g`, a tuple `ε ∈ E g h` has a strict upward evaluation collision
`ε · G = δ · G` (`ε < δ` in `E g h`) if and only if `ε = prependList v w` for some
`v ∈ VCircuitSet g h G` and `w ∈ Ep g h`. -/
theorem collision_iff_vCircuit {g h : ℕ} (hg : 0 < g) (hh : 0 < h) (hle : h ≤ g)
    {G : ℕ → ℕ} (hG : InHClass g h G) {ε : ℕ →₀ ℕ} (hε : ε ∈ E g h) :
    HasCollision g h G ε ↔
      ∃ v ∈ VCircuitSet g h G, ∃ w ∈ Ep g h, ε = prependList v w := by
  constructor
  · intro hcol
    obtain ⟨v, hv, w, hw, rfl⟩ := e_decomp_vCircuitForm hg hh hε
    have hv0 : HasCollision g h G (ofList v) := by
      rw [← prependList_zero v]
      exact vCircuit_collision_transfer hg hh hle hG hv hw (zero_mem_ep hg hh) hcol
    exact ⟨v, mem_vCircuitSet_iff.mpr ⟨hv, hv0⟩, w, hw, rfl⟩
  · rintro ⟨v, hv_mem, w, hw, rfl⟩
    rcases mem_vCircuitSet_iff.mp hv_mem with ⟨hv, hv0⟩
    rw [← prependList_zero v] at hv0
    exact vCircuit_collision_transfer hg hh hle hG hv (zero_mem_ep hg hh) hw hv0

/-! ### Short and long chains, chain roots, and chain classification (`g ≤ h - 1`) -/

/-- Prepending `[0, 0]` to `w ∈ Ep g h` lands in `Eo g h`. -/
theorem prependList_two_zeros_mem_eo {g h : ℕ} (hg : 0 < g) (hh : 0 < h)
    {w : ℕ →₀ ℕ} (hw : w ∈ Ep g h) : prependList [0, 0] w ∈ Eo g h := by
  rw [show [0, 0] = [0] ++ [0] from rfl, prependList_append]
  exact prependList_zero_mem_eo hg hh
    (mem_e_iff.mpr (.inl (prependList_mem_ep (isEpList_cons_single hg .nil) hw)))

/-- Prepending `[0, 0, g]` to `w ∈ Ep g h` lands in `Eo g h`. -/
theorem prependList_two_zeros_g_mem_eo {g h : ℕ} (hg : 0 < g) (hh : 0 < h)
    {w : ℕ →₀ ℕ} (hw : w ∈ Ep g h) : prependList [0, 0, g] w ∈ Eo g h := by
  rw [show [0, 0, g] = [0] ++ [0, g] from rfl, prependList_append]
  exact prependList_zero_mem_eo hg hh
    (mem_e_iff.mpr (.inl (prependList_mem_ep (isEpList_cons_pair hh .nil) hw)))

/-- `lem:long-short-chains` (part 1, short chain): for `w ∈ Ep g h` and `k ≤ g`, iterating
`lub (Eo g h)` `k` times on `prependList [0, 0] w` yields `prependList [0, k] w`, with edge counts
`countG2 = k` and `countHG1 = 0`, and `shiftLeft ... ∈ Em g h ↔ k = g`. -/
theorem shortChain_iterate_eq {g h : ℕ} (hg : 0 < g) (hh : 0 < h)
    {w : ℕ →₀ ℕ} (hw : w ∈ Ep g h) :
    prependList [0, 0] w ∈ Eo g h ∧
    ∀ k ≤ g,
      (lub (Eo g h))^[k] (prependList [0, 0] w) = prependList [0, k] w ∧
      (shiftLeft ((lub (Eo g h))^[k] (prependList [0, 0] w)) ∈ Em g h ↔ k = g) ∧
      countG2 (pathOfIterateLubEo hg hh (prependList_two_zeros_mem_eo hg hh hw) k) = k ∧
      countHG1 (pathOfIterateLubEo hg hh (prependList_two_zeros_mem_eo hg hh hw) k) = 0 := by
  have hsrc : prependList [0, 0] w ∈ Eo g h := prependList_two_zeros_mem_eo hg hh hw
  have hit_all : ∀ k ≤ g, (lub (Eo g h))^[k] (prependList [0, 0] w) = prependList [0, k] w := by
    intro k hk
    have hdst : prependList [0, k] w ∈ Eo g h := by
      rw [show [0, k] = [0] ++ [k] from rfl, prependList_append]
      rcases lt_or_eq_of_le hk with hlt | rfl
      · exact prependList_zero_mem_eo hg hh
          (mem_e_iff.mpr (.inl (prependList_mem_ep (isEpList_cons_single hlt .nil) hw)))
      · exact prependList_zero_mem_eo hg hh (mem_e_iff.mpr (.inr (prependList_mem_em hw)))
    rw [iterate_lub_eo_eq_iff_evalH hg hh hsrc hdst k,
      show [0, k] = 0 :: [k] from rfl, show [0, 0] = 0 :: [0] from rfl,
      shiftLeft_prependList_cons, shiftLeft_prependList_cons,
      evalSeq_cons, evalSeq_cons, HSeq_zero]
    ring
  have hem_all : ∀ k ≤ g,
      shiftLeft ((lub (Eo g h))^[k] (prependList [0, 0] w)) ∈ Em g h ↔ k = g := by
    intro k hk
    rw [hit_all k hk, show [0, k] = 0 :: [k] from rfl, shiftLeft_prependList_cons]
    refine ⟨fun hEm ↦ ?_, fun hkg ↦ by rw [hkg]; exact prependList_mem_em hw⟩
    rcases mem_em_def.mp hEm with ⟨_, _, h0, _⟩
    simpa using h0
  refine ⟨hsrc, fun k hk ↦ ⟨hit_all k hk, hem_all k hk, ?_⟩⟩
  induction k with
  | zero => exact ⟨countG2_pathOfIterateLubEo_zero hg hh hsrc,
      countHG1_pathOfIterateLubEo_zero hg hh hsrc⟩
  | succ k ih =>
    obtain ⟨ih_g2, ih_hg1⟩ := ih (by omega)
    have hnot : shiftLeft ((lub (Eo g h))^[k] (prependList [0, 0] w)) ∉ Em g h := by
      rw [hem_all k (by omega)]; omega
    obtain ⟨sg2, shg1⟩ := (counts_pathOfIterateLubEo_succ hg hh hsrc k).2 hnot
    omega

/-- `lem:long-short-chains` (part 2, long chain): for `w ∈ Ep g h`, iterating `lub (Eo g h)`
on `prependList [0, 0, g] w` visits `prependList [0, k, g] w` for `k < h` and
`prependList [0, k - h, 0] (lub (E g h) w)` for `h ≤ k ≤ h + g`, with `countG2 = k`,
`countHG1 = 0`, and `shiftLeft ... ∈ Em g h ↔ k = h + g`. -/
theorem longChain_iterate_eq {g h : ℕ} (hg : 0 < g) (hh : 0 < h)
    {w : ℕ →₀ ℕ} (hw : w ∈ Ep g h) :
    prependList [0, 0, g] w ∈ Eo g h ∧
    (∀ k < h, (lub (Eo g h))^[k] (prependList [0, 0, g] w) = prependList [0, k, g] w) ∧
    (∀ j ≤ g, (lub (Eo g h))^[h + j] (prependList [0, 0, g] w) =
      prependList [0, j, 0] (lub (E g h) w)) ∧
    ∀ k ≤ h + g,
      (shiftLeft ((lub (Eo g h))^[k] (prependList [0, 0, g] w)) ∈ Em g h ↔ k = h + g) ∧
      countG2 (pathOfIterateLubEo hg hh (prependList_two_zeros_g_mem_eo hg hh hw) k) = k ∧
      countHG1 (pathOfIterateLubEo hg hh (prependList_two_zeros_g_mem_eo hg hh hw) k) = 0 := by
  have hsrc : prependList [0, 0, g] w ∈ Eo g h := prependList_two_zeros_g_mem_eo hg hh hw
  have hit1 : ∀ k < h, (lub (Eo g h))^[k] (prependList [0, 0, g] w) = prependList [0, k, g] w := by
    intro k hk
    have hdst : prependList [0, k, g] w ∈ Eo g h := by
      rw [show [0, k, g] = [0] ++ [k, g] from rfl, prependList_append]
      exact prependList_zero_mem_eo hg hh
        (mem_e_iff.mpr (.inl (prependList_mem_ep (isEpList_cons_pair hk .nil) hw)))
    rw [iterate_lub_eo_eq_iff_evalH hg hh hsrc hdst k,
      show [0, k, g] = 0 :: [k, g] from rfl, show [0, 0, g] = 0 :: [0, g] from rfl,
      shiftLeft_prependList_cons, shiftLeft_prependList_cons,
      show [k, g] = [k] ++ [g] from rfl, show [0, g] = [0] ++ [g] from rfl,
      prependList_append, prependList_append,
      evalSeq_cons, evalSeq_cons, evalSeq_cons, evalSeq_cons, HSeq_zero]
    ring
  have hit2 : ∀ j ≤ g, (lub (Eo g h))^[h + j] (prependList [0, 0, g] w) =
      prependList [0, j, 0] (lub (E g h) w) := by
    intro j hj
    have hz : prependList [0] (lub (E g h) w) ∈ Ep g h :=
      prependList_zero_mem_ep hg hh (lub_mem (e_subset_nnb g h) (e_infinite hg hh) w)
    have hdst : prependList [0, j, 0] (lub (E g h) w) ∈ Eo g h := by
      rw [show [0, j, 0] = [0] ++ ([j] ++ [0]) from rfl, prependList_append, prependList_append]
      rcases lt_or_eq_of_le hj with hlt | rfl
      · exact prependList_zero_mem_eo hg hh
          (mem_e_iff.mpr (.inl (prependList_mem_ep (isEpList_cons_single hlt .nil) hz)))
      · exact prependList_zero_mem_eo hg hh (mem_e_iff.mpr (.inr (prependList_mem_em hz)))
    rw [iterate_lub_eo_eq_iff_evalH hg hh hsrc hdst (h + j),
      show [0, j, 0] = 0 :: [j, 0] from rfl, show [0, 0, g] = 0 :: [0, g] from rfl,
      shiftLeft_prependList_cons, shiftLeft_prependList_cons]
    have hadd := add_gn_prepend_zeros (n := 2) (G := HSeq g h) hg hh
      (by rw [HSeq_def]; exact isRecurrenceSeq_recSeq g h 1 (g + 1)) hw
    have hrep2 : prependList (List.replicate 2 0) = prependList [0, 0] := rfl
    rw [hrep2] at hadd
    have hev_j : evalSeq (HSeq g h) (prependList [j, 0] (lub (E g h) w)) =
        j + evalSeq (HSeq g h) (prependList [0, 0] (lub (E g h) w)) := by
      rw [evalSeq_prependList _ [j, 0], evalSeq_prependList _ [0, 0],
        evalSeq_eq_sum_range (ord_ofList_le [j, 0]),
        evalSeq_eq_sum_range (ord_ofList_le [0, 0])]
      simp [Finset.sum_range_succ, HSeq_zero]
    rw [hev_j, ← hadd, evalSeq_prependList _ [0, 0], evalSeq_prependList _ [0, g],
      evalSeq_eq_sum_range (ord_ofList_le [0, 0]),
      evalSeq_eq_sum_range (ord_ofList_le [0, g])]
    simp [Finset.sum_range_succ, HSeq_add_two, HSeq_one, HSeq_zero]; ring
  have hem_all : ∀ k ≤ h + g,
      shiftLeft ((lub (Eo g h))^[k] (prependList [0, 0, g] w)) ∈ Em g h ↔ k = h + g := by
    intro k hk
    by_cases hlt : k < h
    · rw [hit1 k hlt, show [0, k, g] = 0 :: [k, g] from rfl, shiftLeft_prependList_cons]
      have hEp : prependList [k, g] w ∈ Ep g h :=
        prependList_mem_ep (isEpList_cons_pair hlt .nil) hw
      exact ⟨fun hEm ↦ absurd hEm (Set.disjoint_left.mp (ep_disjoint_em g h) hEp), by omega⟩
    · obtain ⟨j, rfl⟩ : ∃ j, k = h + j := ⟨k - h, by omega⟩
      have hj : j ≤ g := by omega
      have hz : prependList [0] (lub (E g h) w) ∈ Ep g h :=
        prependList_zero_mem_ep hg hh (lub_mem (e_subset_nnb g h) (e_infinite hg hh) w)
      rw [hit2 j hj, show [0, j, 0] = 0 :: ([j] ++ [0]) from rfl, shiftLeft_prependList_cons,
        prependList_append]
      refine ⟨fun hEm ↦ ?_, fun hjeq ↦ ?_⟩
      · rcases mem_em_def.mp hEm with ⟨_, _, h0, _⟩
        have hjg : j = g := by simpa using h0
        omega
      · have hjg : j = g := by omega
        rw [hjg]; exact prependList_mem_em hz
  refine ⟨hsrc, hit1, hit2, fun k hk ↦ ⟨hem_all k hk, ?_⟩⟩
  induction k with
  | zero => exact ⟨countG2_pathOfIterateLubEo_zero hg hh hsrc,
      countHG1_pathOfIterateLubEo_zero hg hh hsrc⟩
  | succ k ih =>
    obtain ⟨ih_g2, ih_hg1⟩ := ih (by omega)
    have hnot : shiftLeft ((lub (Eo g h))^[k] (prependList [0, 0, g] w)) ∉ Em g h := by
      rw [hem_all k (by omega)]; omega
    obtain ⟨sg2, shg1⟩ := (counts_pathOfIterateLubEo_succ hg hh hsrc k).2 hnot
    omega

/-- Chain root (`def:chains`): obtained from `ε ∈ Eo g h` by zeroing `ε 1` while keeping `ε 0 = 0`
and all `ε k` (`k ≥ 2`) unchanged, i.e., `prependList [0, 0] (shiftLeft (shiftLeft ε))`. -/
noncomputable def chainRoot (ε : ℕ →₀ ℕ) : ℕ →₀ ℕ :=
  prependList [0, 0] (shiftLeft (shiftLeft ε))

/-- Unfolding equation for `chainRoot`. -/
theorem chainRoot_def (ε : ℕ →₀ ℕ) :
    chainRoot ε = prependList [0, 0] (shiftLeft (shiftLeft ε)) := by
  rfl

private theorem chainRoot_apply_lt (ε : ℕ →₀ ℕ) {k : ℕ} (hk : k < 2) :
    chainRoot ε k = 0 := by
  rw [chainRoot_def, prependList_apply]
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> simp

private theorem chainRoot_apply_add_two (ε : ℕ →₀ ℕ) (k : ℕ) :
    chainRoot ε (k + 2) = ε (k + 2) := by
  rw [chainRoot_def, prependList_apply]
  simp [shiftLeft_apply, Nat.add_assoc]

/-- `def:chains` & `lem:long-short-chains`: when `g ≤ h - 1` and `ε ∈ Eo g h`, `chainRoot ε` is the
largest `τ ∈ Eo g h` with `τ ≤ ε` and `τ 1 = 0`, decomposes as `(0 : 0 : w)` (`s ≤ g` along a
short chain) or `(0 : 0, g : w)` (`s < h` along a long chain), and iterates to `ε` in `s = ε 1`
steps. -/
theorem chainRoot_spec {g h : ℕ} (hg : 0 < g) (hh : 0 < h) (hle : g ≤ h - 1)
    {ε : ℕ →₀ ℕ} (hε : ε ∈ Eo g h) :
    chainRoot ε ∈ Eo g h ∧
      chainRoot ε 1 = 0 ∧
      toColex (chainRoot ε) ≤ toColex ε ∧
      (∀ τ ∈ Eo g h, τ 1 = 0 → toColex τ ≤ toColex ε → toColex τ ≤ toColex (chainRoot ε)) ∧
      ((∃ w ∈ Ep g h, chainRoot ε = prependList [0, 0] w ∧ ε 1 ≤ g ∧
          (lub (Eo g h))^[ε 1] (chainRoot ε) = ε) ∨
        (∃ w ∈ Ep g h, chainRoot ε = prependList [0, 0, g] w ∧ ε 1 < h ∧
          (lub (Eo g h))^[ε 1] (chainRoot ε) = ε)) := by
  let s₂ := shiftLeft (shiftLeft ε)
  have hs1 : shiftLeft ε ∈ E g h := shiftLeft_mem_e_of_eo hε
  have hs2 : s₂ ∈ E g h := shiftLeft_mem_e hs1
  have hcr_eo : chainRoot ε ∈ Eo g h := by
    rw [chainRoot_def, show [0, 0] = [0] ++ [0] from rfl, prependList_append]
    exact prependList_zero_mem_eo hg hh (mem_e_iff.mpr (.inl (prependList_zero_mem_ep hg hh hs2)))
  have hcr_eq_of_zero : ∀ {τ : ℕ →₀ ℕ}, τ 0 = 0 → τ 1 = 0 →
      (∀ k, τ (k + 2) = ε (k + 2)) → τ = chainRoot ε := fun {τ} h0 h1 hge ↦ by
    ext k
    rcases k with _ | _ | k
    · rw [h0, chainRoot_apply_lt ε (by omega)]
    · rw [h1, chainRoot_apply_lt ε (by omega)]
    · rw [hge k, chainRoot_apply_add_two]
  have hle_cr : toColex (chainRoot ε) ≤ toColex ε := by
    by_cases h1 : ε 1 = 0
    · rw [← hcr_eq_of_zero (mem_eo_iff.mp hε).2 h1 (fun _ ↦ rfl)]
    · refine le_of_lt (toColex_lt_iff.mpr ⟨1,
        by rw [chainRoot_apply_lt ε (by omega)]; exact Nat.pos_of_ne_zero h1, fun k hk ↦ ?_⟩)
      rcases k with _ | _ | k <;> [omega; omega; exact chainRoot_apply_add_two ε k]
  have hmax : ∀ τ ∈ Eo g h, τ 1 = 0 → toColex τ ≤ toColex ε →
      toColex τ ≤ toColex (chainRoot ε) := fun τ hτ hτ1 hτle ↦ by
    have hτ0 : τ 0 = 0 := (mem_eo_iff.mp hτ).2
    rcases eq_or_lt_of_le hτle with hτeq | hτlt
    · obtain rfl : τ = ε := toColex.injective hτeq
      rw [← hcr_eq_of_zero hτ0 hτ1 (fun _ ↦ rfl)]
    · rcases toColex_lt_iff.mp hτlt with ⟨m, hm, hgt⟩
      by_cases hm2 : m < 2
      · rw [hcr_eq_of_zero hτ0 hτ1 (fun k ↦ hgt (k + 2) (by omega))]
      · refine le_of_lt (toColex_lt_iff.mpr ⟨m, ?_, fun k hk ↦ ?_⟩)
        · rw [show m = (m - 2) + 2 by omega, chainRoot_apply_add_two]
          simpa [show (m - 2) + 2 = m by omega] using hm
        · rw [show k = (k - 2) + 2 by omega, chainRoot_apply_add_two]
          simpa [show (k - 2) + 2 = k by omega] using hgt k hk
  have hit_step : (lub (Eo g h))^[ε 1] (chainRoot ε) = ε := by
    rw [iterate_lub_eo_eq_iff_evalH hg hh hcr_eo hε (ε 1)]
    have hsh_e : shiftLeft ε = prependList [ε 1] s₂ := by
      ext k; cases k <;> simp [s₂, shiftLeft_apply]
    have hsh_cr : shiftLeft (chainRoot ε) = prependList [0] s₂ := by
      rw [chainRoot_def, show [0, 0] = 0 :: [0] from rfl, shiftLeft_prependList_cons]
    rw [hsh_e, hsh_cr, evalSeq_cons, evalSeq_cons, HSeq_zero]; ring
  refine ⟨hcr_eo, chainRoot_apply_lt ε (by omega), hle_cr, hmax, ?_⟩
  rcases e_cases_left hs2 with hs2_ep | ⟨w, hw, hs2_eq⟩
  · have h1_le_g : ε 1 ≤ g := by
      rcases e_cases_left hs1 with hs1_ep | ⟨_, _, heq1⟩
      · rcases ep_cases_left hs1_ep with h0 | ⟨c, hc, _, _, heq1⟩ | ⟨c, _, v', hv', heq1⟩
        · have : ε 1 = 0 := by simpa [shiftLeft_apply] using congrArg (· 0) h0
          omega
        · have : ε 1 = c := by simpa [shiftLeft_apply] using congrArg (· 0) heq1
          omega
        · exfalso
          have hs2_em : s₂ = prependList [g] v' := by
            simpa only [s₂, shiftLeft_prependList_cons, prependList_nil] using
              congrArg shiftLeft heq1
          exact Set.disjoint_left.mp (ep_disjoint_em g h) hs2_ep (hs2_em ▸ prependList_mem_em hv')
      · have : ε 1 = g := by simpa [shiftLeft_apply] using congrArg (· 0) heq1
        omega
    exact .inl ⟨s₂, hs2_ep, rfl, h1_le_g, hit_step⟩
  · have hcr_form : chainRoot ε = prependList [0, 0, g] w := by
      rw [chainRoot_def, show shiftLeft (shiftLeft ε) = s₂ from rfl, hs2_eq, ← prependList_append]
      rfl
    have h1_lt_h : ε 1 < h := by
      have hb := mem_nnb_iff.mp (eo_subset_nnb g h hε) 1
      rw [baseBound_def, max_eq_right hle] at hb
      omega
    exact .inr ⟨w, hw, hcr_form, h1_lt_h, hit_step⟩

/-- `lem:chain-roots`: for every short chain root `prependList [0, 0] wᵢ` (`0 ≤ k ≤ g`) and every
long chain root `prependList [0, 0, g] wᵢ` (`0 ≤ k ≤ h + g`) with `w₁, w₂ ∈ Ep g h`, the second
entry `(· 1)`, the first-entry block flags `Em`/`Ep`, first-entry extension admissibility, and
edge counts `countG2`/`countHG1` are independent of `wᵢ`. -/
theorem chain_roots_invariance {g h : ℕ} (hg : 0 < g) (hh : 0 < h)
    {w₁ w₂ : ℕ →₀ ℕ} (hw₁ : w₁ ∈ Ep g h) (hw₂ : w₂ ∈ Ep g h) :
    (∀ k ≤ g,
      ((lub (Eo g h))^[k] (prependList [0, 0] w₁)) 1 =
        ((lub (Eo g h))^[k] (prependList [0, 0] w₂)) 1 ∧
      (shiftLeft ((lub (Eo g h))^[k] (prependList [0, 0] w₁)) ∈ Em g h ↔
        shiftLeft ((lub (Eo g h))^[k] (prependList [0, 0] w₂)) ∈ Em g h) ∧
      (∀ t : ℕ, Finsupp.single 0 t + (lub (Eo g h))^[k] (prependList [0, 0] w₁) ∈ E g h ↔
        Finsupp.single 0 t + (lub (Eo g h))^[k] (prependList [0, 0] w₂) ∈ E g h)) ∧
    (∀ k ≤ h + g,
      ((lub (Eo g h))^[k] (prependList [0, 0, g] w₁)) 1 =
        ((lub (Eo g h))^[k] (prependList [0, 0, g] w₂)) 1 ∧
      (shiftLeft ((lub (Eo g h))^[k] (prependList [0, 0, g] w₁)) ∈ Em g h ↔
        shiftLeft ((lub (Eo g h))^[k] (prependList [0, 0, g] w₂)) ∈ Em g h) ∧
      (∀ t : ℕ, Finsupp.single 0 t + (lub (Eo g h))^[k] (prependList [0, 0, g] w₁) ∈ E g h ↔
        Finsupp.single 0 t + (lub (Eo g h))^[k] (prependList [0, 0, g] w₂) ∈ E g h)) := by
  have hsc₁ := shortChain_iterate_eq hg hh hw₁
  have hsc₂ := shortChain_iterate_eq hg hh hw₂
  have hlc₁ := longChain_iterate_eq hg hh hw₁
  have hlc₂ := longChain_iterate_eq hg hh hw₂
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · have hit₁ := (hsc₁.2 k hk).1
    have hit₂ := (hsc₂.2 k hk).1
    have hem : shiftLeft ((lub (Eo g h))^[k] (prependList [0, 0] w₁)) ∈ Em g h ↔
        shiftLeft ((lub (Eo g h))^[k] (prependList [0, 0] w₂)) ∈ Em g h :=
      (hsc₁.2 k hk).2.1.trans (hsc₂.2 k hk).2.1.symm
    have hk₁_eo := iterate_lub_eo_mem hg hh hsc₁.1 k
    have hk₂_eo := iterate_lub_eo_mem hg hh hsc₂.1 k
    refine ⟨by rw [hit₁, hit₂]; simp, hem, fun t ↦ ?_⟩
    have hs₁ := single_add_mem_e_iff_of_eo hg hk₁_eo t
    have hs₂ := single_add_mem_e_iff_of_eo hg hk₂_eo t
    rcases mem_e_iff.mp (shiftLeft_mem_e_of_eo hk₁_eo) with h1_ep | h1_em
    · have hnot1 := Set.disjoint_left.mp (ep_disjoint_em g h) h1_ep
      have h2_ep := (mem_e_iff.mp (shiftLeft_mem_e_of_eo hk₂_eo)).resolve_right (mt hem.mpr hnot1)
      rw [hs₁.1 h1_ep, hs₂.1 h2_ep]
    · rw [hs₁.2 h1_em, hs₂.2 (hem.mp h1_em)]
  · have h1_eq : ((lub (Eo g h))^[k] (prependList [0, 0, g] w₁)) 1 =
        ((lub (Eo g h))^[k] (prependList [0, 0, g] w₂)) 1 := by
      by_cases hlt : k < h
      · rw [hlc₁.2.1 k hlt, hlc₂.2.1 k hlt]; simp
      · obtain ⟨j, rfl⟩ : ∃ j, k = h + j := ⟨k - h, by omega⟩
        rw [hlc₁.2.2.1 j (by omega), hlc₂.2.2.1 j (by omega)]; simp
    have hem : shiftLeft ((lub (Eo g h))^[k] (prependList [0, 0, g] w₁)) ∈ Em g h ↔
        shiftLeft ((lub (Eo g h))^[k] (prependList [0, 0, g] w₂)) ∈ Em g h :=
      (hlc₁.2.2.2 k hk).1.trans (hlc₂.2.2.2 k hk).1.symm
    have hk₁_eo := iterate_lub_eo_mem hg hh hlc₁.1 k
    have hk₂_eo := iterate_lub_eo_mem hg hh hlc₂.1 k
    refine ⟨h1_eq, hem, fun t ↦ ?_⟩
    have hs₁ := single_add_mem_e_iff_of_eo hg hk₁_eo t
    have hs₂ := single_add_mem_e_iff_of_eo hg hk₂_eo t
    rcases mem_e_iff.mp (shiftLeft_mem_e_of_eo hk₁_eo) with h1_ep | h1_em
    · have hnot1 := Set.disjoint_left.mp (ep_disjoint_em g h) h1_ep
      have h2_ep := (mem_e_iff.mp (shiftLeft_mem_e_of_eo hk₂_eo)).resolve_right (mt hem.mpr hnot1)
      rw [hs₁.1 h1_ep, hs₂.1 h2_ep]
    · rw [hs₁.2 h1_em, hs₂.2 (hem.mp h1_em)]

/-- Prefix list shape in `eq:V-forms-chain` (`def:V-chains`): either `[a, b]` with `a ≤ g`, `b < g`,
`0 < h`, or `[a, b, g]` with `a ≤ g`, `b < h`, `0 < g`. -/
def IsVChainForm (g h : ℕ) (v : List ℕ) : Prop :=
  (∃ a b : ℕ, a ≤ g ∧ b < g ∧ 0 < h ∧ v = [a, b]) ∨
  (∃ a b : ℕ, a ≤ g ∧ b < h ∧ 0 < g ∧ v = [a, b, g])

/-- Unfolding characterization of `IsVChainForm`. -/
theorem isVChainForm_def (g h : ℕ) (v : List ℕ) :
    IsVChainForm g h v ↔
      (∃ a b : ℕ, a ≤ g ∧ b < g ∧ 0 < h ∧ v = [a, b]) ∨
      (∃ a b : ℕ, a ≤ g ∧ b < h ∧ 0 < g ∧ v = [a, b, g]) := by
  rfl

/-- Every list in `IsVChainForm g h v` satisfies `IsEList g h v` and `2 ≤ v.length ≤ 3`. -/
theorem isVChainForm_props {g h : ℕ} {v : List ℕ} (hv : IsVChainForm g h v) :
    IsEList g h v ∧ 2 ≤ v.length ∧ v.length ≤ 3 := by
  rcases hv with ⟨a, b, ha, hb, _, rfl⟩ | ⟨a, b, ha, hb, _, rfl⟩
  · refine ⟨?_, by simp⟩
    rcases lt_or_eq_of_le ha with hlt | ha_eq
    · exact (isEList_def g h _).mpr (.inl
        (isEpList_cons_single hlt (isEpList_cons_single hb .nil)))
    · rw [ha_eq]
      exact (isEList_def g h _).mpr (.inr ⟨[b], rfl, isEpList_cons_single hb .nil⟩)
  · refine ⟨?_, by simp⟩
    rcases lt_or_eq_of_le ha with hlt | ha_eq
    · exact (isEList_def g h _).mpr (.inl
        (isEpList_cons_single hlt (isEpList_cons_pair hb .nil)))
    · rw [ha_eq]
      exact (isEList_def g h _).mpr (.inr ⟨[b, g], rfl, isEpList_cons_pair hb .nil⟩)

/-- Uniqueness of the `IsVChainForm` prefix decomposition `prependList v w` (`w ∈ Ep g h`). -/
theorem vChainForm_prepend_inj {g h : ℕ} {v₁ v₂ : List ℕ}
    (hv₁ : IsVChainForm g h v₁) (hv₂ : IsVChainForm g h v₂)
    {w₁ w₂ : ℕ →₀ ℕ} (hw₁ : w₁ ∈ Ep g h) (hw₂ : w₂ ∈ Ep g h)
    (heq : prependList v₁ w₁ = prependList v₂ w₂) : v₁ = v₂ ∧ w₁ = w₂ := by
  rcases hv₁ with ⟨a₁, b₁, _, _, _, rfl⟩ | ⟨a₁, b₁, _, _, _, rfl⟩ <;>
    rcases hv₂ with ⟨a₂, b₂, _, _, _, rfl⟩ | ⟨a₂, b₂, _, _, _, rfl⟩
  · have ha : a₁ = a₂ := by simpa using congrArg (· 0) heq
    have hb : b₁ = b₂ := by simpa using congrArg (· 1) heq
    rw [ha, hb] at heq ⊢
    exact ⟨rfl, (prependList_inj_right [a₂, b₂]).mp heq⟩
  · exfalso
    have hs2 : w₁ = prependList [g] w₂ := by
      simpa only [shiftLeft_prependList_cons, prependList_nil] using
        congrArg (fun f ↦ shiftLeft (shiftLeft f)) heq
    exact Set.disjoint_left.mp (ep_disjoint_em g h) hw₁ (hs2 ▸ prependList_mem_em hw₂)
  · exfalso
    have hs2 : prependList [g] w₁ = w₂ := by
      simpa only [shiftLeft_prependList_cons, prependList_nil] using
        congrArg (fun f ↦ shiftLeft (shiftLeft f)) heq
    exact Set.disjoint_left.mp (ep_disjoint_em g h) hw₂ (hs2.symm ▸ prependList_mem_em hw₁)
  · have ha : a₁ = a₂ := by simpa using congrArg (· 0) heq
    have hb : b₁ = b₂ := by simpa using congrArg (· 1) heq
    rw [ha, hb] at heq ⊢
    exact ⟨rfl, (prependList_inj_right [a₂, b₂, g]).mp heq⟩

private theorem vChain_collision_transfer {g h : ℕ} (hg : 0 < g) (hh : 0 < h) (hle : g ≤ h - 1)
    {G : ℕ → ℕ} (hG : InHClass g h G) {v : List ℕ} (hv : IsVChainForm g h v)
    {w₁ w₂ : ℕ →₀ ℕ} (hw₁ : w₁ ∈ Ep g h) (hw₂ : w₂ ∈ Ep g h) :
    HasCollision g h G (prependList v w₁) → HasCollision g h G (prependList v w₂) := by
  intro ⟨δ₁, hδ₁, hlt₁, heq₁⟩
  have hvE : IsEList g h v := (isVChainForm_props hv).1
  let ε₁ := prependList v w₁
  let ε₂ := prependList v w₂
  have hε₁ : ε₁ ∈ E g h := prependList_mem_e_of_isEList hvE hw₁
  have hε₂ : ε₂ ∈ E g h := prependList_mem_e_of_isEList hvE hw₂
  obtain ⟨n, hn_pos, hn_eq, h0lt, _, hd_eq, _, hcnt_z⟩ :=
    collision_pathOfIterateLubEo_spec hg hh hG hε₁ hδ₁ hlt₁ heq₁
  have hcnt0 : countHG1 (pathOfIterateLubEo hg hh (tailTuple_mem_eo hε₁) n) = 0 := hcnt_z hle
  have hwt_n : pathWeight g h G (pathOfIterateLubEo hg hh (tailTuple_mem_eo hε₁) n) = n * G 1 := by
    have hlen := pathLength_eq_countG2_add_countHG1
      (pathOfIterateLubEo hg hh (tailTuple_mem_eo hε₁) n)
    rw [pathLength_pathOfIterateLubEo, hcnt0, add_zero] at hlen
    rw [pathWeight_eq, ← hlen, hcnt0]; ring
  have hinv := chain_roots_invariance hg hh hw₁ hw₂
  rcases hv with ⟨a, b, _, hb, _, rfl⟩ | ⟨a, b, _, hb, _, rfl⟩
  · have hsc₁ := shortChain_iterate_eq hg hh hw₁
    have hsc₂ := shortChain_iterate_eq hg hh hw₂
    have ht₁ : tailTuple ε₁ = prependList [0, b] w₁ := by
      ext k; cases k <;> simp [ε₁, tailTuple_def]
    have ht₂ : tailTuple ε₂ = prependList [0, b] w₂ := by
      ext k; cases k <;> simp [ε₂, tailTuple_def]
    have hb₁ : (lub (Eo g h))^[b] (prependList [0, 0] w₁) = tailTuple ε₁ := by
      rw [ht₁]; exact (hsc₁.2 b hb.le).1
    have hb₂ : (lub (Eo g h))^[b] (prependList [0, 0] w₂) = tailTuple ε₂ := by
      rw [ht₂]; exact (hsc₂.2 b hb.le).1
    have hbn_le : b + n ≤ g := by
      by_contra hgt
      obtain ⟨q, hq⟩ : ∃ q, n = (g - b) + (1 + q) := ⟨b + n - (g + 1), by omega⟩
      have hadd1 := pathOfIterateLubEo_add_counts hg hh (tailTuple_mem_eo hε₁) (g - b) (1 + q)
      have hadd2 := pathOfIterateLubEo_add_counts hg hh
        (iterate_lub_eo_mem hg hh (tailTuple_mem_eo hε₁) (g - b)) 1 q
      have hgb_eq : (lub (Eo g h))^[g - b] (tailTuple ε₁) =
          (lub (Eo g h))^[g] (prependList [0, 0] w₁) := by
        rw [← hb₁, ← Function.iterate_add_apply, show g - b + b = g by omega]
      have hEm_g : shiftLeft ((lub (Eo g h))^[g - b] (tailTuple ε₁)) ∈ Em g h := by
        rw [hgb_eq, (hsc₁.2 g le_rfl).2.1]
      have hstep_g := (counts_pathOfIterateLubEo_succ hg hh
        (iterate_lub_eo_mem hg hh (tailTuple_mem_eo hε₁) (g - b)) 0).1 (by simpa using hEm_g)
      rw [countHG1_pathOfIterateLubEo_zero] at hstep_g
      have hcnt_rw : countHG1 (pathOfIterateLubEo hg hh (tailTuple_mem_eo hε₁) n) =
          countHG1 (pathOfIterateLubEo hg hh (tailTuple_mem_eo hε₁) ((g - b) + (1 + q))) := by
        cases hq.symm; rfl
      rw [hcnt_rw, hadd1, hadd2, hstep_g.2] at hcnt0
      omega
    have hδ₁_decomp : Finsupp.single 0 (δ₁ 0) +
        (lub (Eo g h))^[b + n] (prependList [0, 0] w₁) = δ₁ := by
      rw [Nat.add_comm b n, Function.iterate_add_apply, hb₁, hn_eq,
        ← headTuple_def, headTuple_add_tailTuple]
    have hδ₂_mem : Finsupp.single 0 (δ₁ 0) + (lub (Eo g h))^[n] (tailTuple ε₂) ∈ E g h := by
      have hit₂ : (lub (Eo g h))^[n] (tailTuple ε₂) =
          (lub (Eo g h))^[b + n] (prependList [0, 0] w₂) := by
        rw [Nat.add_comm b n, Function.iterate_add_apply, hb₂]
      rw [hit₂]
      exact ((hinv.1 (b + n) hbn_le).2.2 (δ₁ 0)).mp (hδ₁_decomp.symm ▸ hδ₁)
    have hcnt2_z : countHG1 (pathOfIterateLubEo hg hh (tailTuple_mem_eo hε₂) n) = 0 := by
      have htot := (hsc₂.2 (b + n) hbn_le).2.2.2
      have hadd := pathOfIterateLubEo_add_counts hg hh hsc₂.1 b n
      have hseg : countHG1 (pathOfIterateLubEo hg hh (iterate_lub_eo_mem hg hh hsc₂.1 b) n) =
          countHG1 (pathOfIterateLubEo hg hh (tailTuple_mem_eo hε₂) n) := by
        have hm1 := mul_countHG1_pathOfIterateLubEo_eq hg hh
          (iterate_lub_eo_mem hg hh hsc₂.1 b) n
        have hm2 := mul_countHG1_pathOfIterateLubEo_eq hg hh (tailTuple_mem_eo hε₂) n
        have hl : evalSeq (recSeq g h 1 0)
            ((lub (Eo g h))^[n] ((lub (Eo g h))^[b] (prependList [0, 0] w₂))) =
            evalSeq (recSeq g h 1 0) ((lub (Eo g h))^[n] (tailTuple ε₂)) :=
          congrArg (fun x ↦ evalSeq (recSeq g h 1 0) ((lub (Eo g h))^[n] x)) hb₂
        have hr : evalSeq (recSeq g h 1 0) ((lub (Eo g h))^[b] (prependList [0, 0] w₂)) =
            evalSeq (recSeq g h 1 0) (tailTuple ε₂) := congrArg _ hb₂
        rw [hl, hr, hm2] at hm1
        exact Nat.eq_of_mul_eq_mul_left hh (by omega)
      omega
    have hwt2 : pathWeight g h G (pathOfIterateLubEo hg hh (tailTuple_mem_eo hε₂) n) =
        n * G 1 := by
      have hlen := pathLength_eq_countG2_add_countHG1
        (pathOfIterateLubEo hg hh (tailTuple_mem_eo hε₂) n)
      rw [pathLength_pathOfIterateLubEo, hcnt2_z, add_zero] at hlen
      rw [pathWeight_eq, ← hlen, hcnt2_z]; ring
    have h0_eq : ε₁ 0 = ε₂ 0 := by simp [ε₁, ε₂]
    exact hasCollision_of_step_witness hg hh hG hε₂ hn_pos (h0_eq ▸ h0lt) hδ₂_mem
      (by rw [← h0_eq, hd_eq, hwt_n, hwt2])
  · have hlc₁ := longChain_iterate_eq hg hh hw₁
    have hlc₂ := longChain_iterate_eq hg hh hw₂
    have ht₁ : tailTuple ε₁ = prependList [0, b, g] w₁ := by
      ext k; rcases k with _ | _ | _ | k <;> simp [ε₁, tailTuple_def]
    have ht₂ : tailTuple ε₂ = prependList [0, b, g] w₂ := by
      ext k; rcases k with _ | _ | _ | k <;> simp [ε₂, tailTuple_def]
    have hb₁ : (lub (Eo g h))^[b] (prependList [0, 0, g] w₁) = tailTuple ε₁ := by
      rw [ht₁]; exact hlc₁.2.1 b hb
    have hb₂ : (lub (Eo g h))^[b] (prependList [0, 0, g] w₂) = tailTuple ε₂ := by
      rw [ht₂]; exact hlc₂.2.1 b hb
    have hbn_le : b + n ≤ h + g := by
      by_contra hgt
      obtain ⟨q, hq⟩ : ∃ q, n = (h + g - b) + (1 + q) := ⟨b + n - (h + g + 1), by omega⟩
      have hadd1 := pathOfIterateLubEo_add_counts hg hh (tailTuple_mem_eo hε₁) (h + g - b) (1 + q)
      have hadd2 := pathOfIterateLubEo_add_counts hg hh
        (iterate_lub_eo_mem hg hh (tailTuple_mem_eo hε₁) (h + g - b)) 1 q
      have hgb_eq : (lub (Eo g h))^[h + g - b] (tailTuple ε₁) =
          (lub (Eo g h))^[h + g] (prependList [0, 0, g] w₁) := by
        rw [← hb₁, ← Function.iterate_add_apply, show h + g - b + b = h + g by omega]
      have hEm_hg : shiftLeft ((lub (Eo g h))^[h + g - b] (tailTuple ε₁)) ∈ Em g h := by
        rw [hgb_eq, (hlc₁.2.2.2 (h + g) le_rfl).1]
      have hstep_hg := (counts_pathOfIterateLubEo_succ hg hh
        (iterate_lub_eo_mem hg hh (tailTuple_mem_eo hε₁) (h + g - b)) 0).1 (by simpa using hEm_hg)
      rw [countHG1_pathOfIterateLubEo_zero] at hstep_hg
      have hcnt_rw : countHG1 (pathOfIterateLubEo hg hh (tailTuple_mem_eo hε₁) n) =
          countHG1 (pathOfIterateLubEo hg hh (tailTuple_mem_eo hε₁) ((h + g - b) + (1 + q))) := by
        cases hq.symm; rfl
      rw [hcnt_rw, hadd1, hadd2, hstep_hg.2] at hcnt0
      omega
    have hδ₁_decomp : Finsupp.single 0 (δ₁ 0) +
        (lub (Eo g h))^[b + n] (prependList [0, 0, g] w₁) = δ₁ := by
      rw [Nat.add_comm b n, Function.iterate_add_apply, hb₁, hn_eq,
        ← headTuple_def, headTuple_add_tailTuple]
    have hδ₂_mem : Finsupp.single 0 (δ₁ 0) + (lub (Eo g h))^[n] (tailTuple ε₂) ∈ E g h := by
      have hit₂ : (lub (Eo g h))^[n] (tailTuple ε₂) =
          (lub (Eo g h))^[b + n] (prependList [0, 0, g] w₂) := by
        rw [Nat.add_comm b n, Function.iterate_add_apply, hb₂]
      rw [hit₂]
      exact ((hinv.2 (b + n) hbn_le).2.2 (δ₁ 0)).mp (hδ₁_decomp.symm ▸ hδ₁)
    have hcnt2_z : countHG1 (pathOfIterateLubEo hg hh (tailTuple_mem_eo hε₂) n) = 0 := by
      have htot := (hlc₂.2.2.2 (b + n) hbn_le).2.2
      have hadd := pathOfIterateLubEo_add_counts hg hh hlc₂.1 b n
      have hseg : countHG1 (pathOfIterateLubEo hg hh (iterate_lub_eo_mem hg hh hlc₂.1 b) n) =
          countHG1 (pathOfIterateLubEo hg hh (tailTuple_mem_eo hε₂) n) := by
        have hm1 := mul_countHG1_pathOfIterateLubEo_eq hg hh
          (iterate_lub_eo_mem hg hh hlc₂.1 b) n
        have hm2 := mul_countHG1_pathOfIterateLubEo_eq hg hh (tailTuple_mem_eo hε₂) n
        have hl : evalSeq (recSeq g h 1 0)
            ((lub (Eo g h))^[n] ((lub (Eo g h))^[b] (prependList [0, 0, g] w₂))) =
            evalSeq (recSeq g h 1 0) ((lub (Eo g h))^[n] (tailTuple ε₂)) :=
          congrArg (fun x ↦ evalSeq (recSeq g h 1 0) ((lub (Eo g h))^[n] x)) hb₂
        have hr : evalSeq (recSeq g h 1 0) ((lub (Eo g h))^[b] (prependList [0, 0, g] w₂)) =
            evalSeq (recSeq g h 1 0) (tailTuple ε₂) := congrArg _ hb₂
        rw [hl, hr, hm2] at hm1
        exact Nat.eq_of_mul_eq_mul_left hh (by omega)
      omega
    have hwt2 : pathWeight g h G (pathOfIterateLubEo hg hh (tailTuple_mem_eo hε₂) n) =
        n * G 1 := by
      have hlen := pathLength_eq_countG2_add_countHG1
        (pathOfIterateLubEo hg hh (tailTuple_mem_eo hε₂) n)
      rw [pathLength_pathOfIterateLubEo, hcnt2_z, add_zero] at hlen
      rw [pathWeight_eq, ← hlen, hcnt2_z]; ring
    have h0_eq : ε₁ 0 = ε₂ 0 := by simp [ε₁, ε₂]
    exact hasCollision_of_step_witness hg hh hG hε₂ hn_pos (h0_eq ▸ h0lt) hδ₂_mem
      (by rw [← h0_eq, hd_eq, hwt_n, hwt2])

/-- `def:V-chains`: the set `V` of finite prefix lists `v` of the form `eq:V-forms-chain`
(`IsVChainForm g h v`) such that `ofList v` collides with a strictly larger tuple in `E g h`. -/
def VChainSet (g h : ℕ) (G : ℕ → ℕ) : Set (List ℕ) :=
  {v | IsVChainForm g h v ∧ HasCollision g h G (ofList v)}

/-- Membership characterization for `VChainSet`. -/
@[simp]
theorem mem_vChainSet_iff {g h : ℕ} {G : ℕ → ℕ} {v : List ℕ} :
    v ∈ VChainSet g h G ↔ IsVChainForm g h v ∧ HasCollision g h G (ofList v) := by
  rfl

/-- `prop:V-chain`: when `g ≤ h - 1`, a tuple `ε ∈ E g h` has a strict upward evaluation collision
`ε · G = δ · G` (`ε < δ` in `E g h`) if and only if `ε = prependList v w` for some
`v ∈ VChainSet g h G` and `w ∈ Ep g h`. -/
theorem collision_iff_vChain {g h : ℕ} (hg : 0 < g) (hh : 0 < h) (hle : g ≤ h - 1)
    {G : ℕ → ℕ} (hG : InHClass g h G) {ε : ℕ →₀ ℕ} (hε : ε ∈ E g h) :
    HasCollision g h G ε ↔
      ∃ v ∈ VChainSet g h G, ∃ w ∈ Ep g h, ε = prependList v w := by
  constructor
  · intro hcol
    rcases mem_e_iff.mp (shiftLeft_mem_e hε) with hsh_ep | hsh_em
    · have ha_le : ε 0 ≤ g := by
        exact ((single_add_mem_e_iff_of_eo hg (tailTuple_mem_eo hε) (ε 0)).1
          (by simpa [tailTuple_def] using hsh_ep)).mp
          (by rw [← headTuple_def, headTuple_add_tailTuple]; exact hε)
      rcases ep_cases_left hsh_ep with h0 | ⟨b, hb, w, hw, hsh_eq⟩ | ⟨b, hb, w, hw, hsh_eq⟩
      · have hε_eq : ε = prependList [ε 0, 0] 0 := by
          ext k; rcases k with _ | k
          · simp
          · have hk := congrArg (· k) h0; simp [shiftLeft_apply] at hk
            cases k <;> simp [hk]
        have hv : IsVChainForm g h [ε 0, 0] := .inl ⟨ε 0, 0, ha_le, hg, hh, rfl⟩
        have hv0 : HasCollision g h G (ofList [ε 0, 0]) := by
          rw [← prependList_zero]
          exact hε_eq ▸ hcol
        exact ⟨[ε 0, 0], mem_vChainSet_iff.mpr ⟨hv, hv0⟩, 0, zero_mem_ep hg hh, hε_eq⟩
      · have hε_eq : ε = prependList [ε 0, b] w := by
          conv_lhs => rw [← prependList_head_shiftLeft ε, hsh_eq, ← prependList_append]
          rfl
        have hv : IsVChainForm g h [ε 0, b] := .inl ⟨ε 0, b, ha_le, hb, hh, rfl⟩
        have hv0 : HasCollision g h G (ofList [ε 0, b]) := by
          rw [← prependList_zero]
          exact vChain_collision_transfer hg hh hle hG hv hw (zero_mem_ep hg hh) (hε_eq ▸ hcol)
        exact ⟨[ε 0, b], mem_vChainSet_iff.mpr ⟨hv, hv0⟩, w, hw, hε_eq⟩
      · have hε_eq : ε = prependList [ε 0, b, g] w := by
          conv_lhs => rw [← prependList_head_shiftLeft ε, hsh_eq, ← prependList_append]
          rfl
        have hv : IsVChainForm g h [ε 0, b, g] := .inr ⟨ε 0, b, ha_le, hb, hg, rfl⟩
        have hv0 : HasCollision g h G (ofList [ε 0, b, g]) := by
          rw [← prependList_zero]
          exact vChain_collision_transfer hg hh hle hG hv hw (zero_mem_ep hg hh) (hε_eq ▸ hcol)
        exact ⟨[ε 0, b, g], mem_vChainSet_iff.mpr ⟨hv, hv0⟩, w, hw, hε_eq⟩
    · exfalso
      rcases hcol with ⟨δ, hδ, hlt, heq⟩
      obtain ⟨n, hn_pos, _, _, _, _, _, hcnt_z⟩ :=
        collision_pathOfIterateLubEo_spec hg hh hG hε hδ hlt heq
      have hcnt0 := hcnt_z hle
      obtain ⟨q, rfl⟩ : ∃ q, n = 1 + q := ⟨n - 1, by omega⟩
      have hadd := pathOfIterateLubEo_add_counts hg hh (tailTuple_mem_eo hε) 1 q
      have hEm_t : shiftLeft (tailTuple ε) ∈ Em g h := by simpa [tailTuple_def] using hsh_em
      have hstep := (counts_pathOfIterateLubEo_succ hg hh (tailTuple_mem_eo hε) 0).1
        (by simpa using hEm_t)
      rw [countHG1_pathOfIterateLubEo_zero hg hh (tailTuple_mem_eo hε)] at hstep
      rw [hadd, hstep.2] at hcnt0
      omega
  · rintro ⟨v, hv_mem, w, hw, rfl⟩
    rcases mem_vChainSet_iff.mp hv_mem with ⟨hv, hv0⟩
    rw [← prependList_zero v] at hv0
    exact vChain_collision_transfer hg hh hle hG hv (zero_mem_ep hg hh) hw hv0

/-! ### `def:V-ep`, Algorithm `alg:steps`, and unified finite prefix set `vPrefixFinset` -/

/-- `def:V-ep`: the collection `V_ε` of colliding ordered pairs `(v, w)` in `E g h × E g h` with
`tailTuple v = ε`, `toColex v < toColex w`, and `evalSeq G v = evalSeq G w`. -/
def VEpSet (g h : ℕ) (G : ℕ → ℕ) (ε : ℕ →₀ ℕ) : Set ((ℕ →₀ ℕ) × (ℕ →₀ ℕ)) :=
  {p | p.1 ∈ E g h ∧ p.2 ∈ E g h ∧ tailTuple p.1 = ε ∧
    toColex p.1 < toColex p.2 ∧ evalSeq G p.1 = evalSeq G p.2}

/-- Membership characterization for `VEpSet`. -/
@[simp]
theorem mem_vEpSet_iff {g h : ℕ} {G : ℕ → ℕ} {ε : ℕ →₀ ℕ} {p : (ℕ →₀ ℕ) × (ℕ →₀ ℕ)} :
    p ∈ VEpSet g h G ε ↔
      p.1 ∈ E g h ∧ p.2 ∈ E g h ∧ tailTuple p.1 = ε ∧
        toColex p.1 < toColex p.2 ∧ evalSeq G p.1 = evalSeq G p.2 := by
  rfl

/-- Explicit finite step bound `g * (g + 1) + h + g` for Algorithm `alg:steps`. -/
def algoStepBound (g h : ℕ) : ℕ :=
  g * (g + 1) + h + g

/-- Unfolding equation for `algoStepBound`. -/
theorem algoStepBound_def (g h : ℕ) : algoStepBound g h = g * (g + 1) + h + g := by
  rfl

/-- Finite set computed by Algorithm `alg:steps`: enumerates `1 ≤ n ≤ algoStepBound g h` and
`0 ≤ t₁ < s₁ < baseBound g h` such that `ε' = single 0 s₁ + ε ∈ E g h`,
`δ' = single 0 t₁ + (lub (Eo g h))^[n] ε ∈ E g h`, and `(s₁ - t₁) * G 0 = pathWeight γ`. -/
noncomputable def algoVEpFinset {g h : ℕ} (hg : 0 < g) (hh : 0 < h) (G : ℕ → ℕ)
    {ε : ℕ →₀ ℕ} (hε : ε ∈ Eo g h) : Finset ((ℕ →₀ ℕ) × (ℕ →₀ ℕ)) := by
  classical
  exact (Finset.Icc 1 (algoStepBound g h)).biUnion fun n ↦
    let δ := (lub (Eo g h))^[n] ε
    let wt := pathWeight g h G (pathOfIterateLubEo hg hh hε n)
    ((Finset.range (baseBound g h) ×ˢ Finset.range (baseBound g h)).filter fun st ↦
      st.2 < st.1 ∧
      Finsupp.single 0 st.1 + ε ∈ E g h ∧
      Finsupp.single 0 st.2 + δ ∈ E g h ∧
      (st.1 - st.2) * G 0 = wt).image fun st ↦
        (Finsupp.single 0 st.1 + ε, Finsupp.single 0 st.2 + δ)

/-- `alg:steps` completeness & soundness: `algoVEpFinset` terminates in finitely many steps and
computes `VEpSet g h G ε` exactly. -/
theorem coe_algoVEpFinset_eq_vEpSet {g h : ℕ} (hg : 0 < g) (hh : 0 < h) {G : ℕ → ℕ}
    (hG : InHClass g h G) {ε : ℕ →₀ ℕ} (hε : ε ∈ Eo g h) :
    (algoVEpFinset hg hh G hε : Set ((ℕ →₀ ℕ) × (ℕ →₀ ℕ))) = VEpSet g h G ε := by
  classical
  rcases inHClass_def.mp hG with ⟨_, hGrec, _, _⟩
  ext ⟨ε', δ'⟩
  simp only [Finset.mem_coe, algoVEpFinset, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image,
    Finset.mem_filter, Finset.mem_product, Finset.mem_range, mem_vEpSet_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨n, ⟨hn1, _⟩, ⟨s₁, t₁⟩, ⟨⟨_, _⟩, ht_lt, hε'_mem, hδ'_mem, hd_eq⟩, rfl, rfl⟩
    dsimp only at ht_lt hε'_mem hδ'_mem hd_eq ⊢
    have hε0 : ε 0 = 0 := (mem_eo_iff.mp hε).2
    have hδ_eo : (lub (Eo g h))^[n] ε ∈ Eo g h := iterate_lub_eo_mem hg hh hε n
    have hδ0 : ((lub (Eo g h))^[n] ε) 0 = 0 := (mem_eo_iff.mp hδ_eo).2
    have htail_ε : tailTuple ε = ε := by ext k; cases k <;> simp [hε0]
    have ht_ε' : tailTuple (Finsupp.single 0 s₁ + ε) = ε := by
      rw [tailTuple_single_zero_add_of_eo, htail_ε]
    have htlt : toColex ε < toColex ((lub (Eo g h))^[n] ε) :=
      toColex_lt_iterate_lub_eo_pos hg hh ε hn1
    have hlt' : toColex (Finsupp.single 0 s₁ + ε) <
        toColex (Finsupp.single 0 t₁ + (lub (Eo g h))^[n] ε) :=
      toColex_single_zero_add_lt_of_eo hε0 hδ0 htlt s₁ t₁
    have hev_it := evalSeq_iterate_lub_eo hg hh hGrec hε n
    have hev1 := evalSeq_single_zero_add_of_eo G (τ := ε) s₁
    have hev2 := evalSeq_single_zero_add_of_eo G (τ := (lub (Eo g h))^[n] ε) t₁
    have hmul : t₁ * G 0 + (s₁ - t₁) * G 0 = s₁ * G 0 := by
      rw [← Nat.add_mul, Nat.add_sub_of_le ht_lt.le]
    exact ⟨hε'_mem, hδ'_mem, ht_ε', hlt', by rw [hev1, hev2, hev_it, ← hd_eq]; omega⟩
  · rintro ⟨hε', hδ', rfl, hlt, heq⟩
    obtain ⟨n, hn_pos, hn_eq, h0lt, hm_pos, hd_eq, hhg1_le, hhg1_gt⟩ :=
      collision_pathOfIterateLubEo_spec hg hh hG hε' hδ' hlt heq
    have hn_ub : n ≤ algoStepBound g h := by
      rw [algoStepBound_def]
      let γ₀ := pathOfIterateLubEo hg hh (tailTuple_mem_eo hε') n
      have hlen : n = countG2 γ₀ + countHG1 γ₀ := by
        rw [← pathLength_eq_countG2_add_countHG1, pathLength_pathOfIterateLubEo]
      rcases le_or_gt h g with hle | hgt
      · have hlt_g : countHG1 γ₀ < g := hhg1_le hle
        have hm_bd := countG2_le_of_countHG1_lt hg hh hle γ₀ hlt_g
        have hmul1 : g * (countHG1 γ₀ + 1) ≤ g * g := Nat.mul_le_mul_left g (by omega)
        have hmul2 : g * g ≤ g * (g + 1) := Nat.mul_le_mul_left g (by omega)
        omega
      · have hz : countHG1 γ₀ = 0 := hhg1_gt (by omega)
        have hm_bd := countG2_le_of_countHG1_eq_zero hg hh γ₀ hz
        have hpos_mul : 0 ≤ g * (g + 1) := Nat.zero_le _
        omega
    have hs₁_lt : ε' 0 < baseBound g h := mem_nnb_iff.mp (mem_e_mem_nnb hε') 0
    have ht₁_lt : δ' 0 < baseBound g h := mem_nnb_iff.mp (mem_e_mem_nnb hδ') 0
    have hε'_decomp : Finsupp.single 0 (ε' 0) + tailTuple ε' = ε' := by
      rw [← headTuple_def, headTuple_add_tailTuple]
    have hδ'_decomp : Finsupp.single 0 (δ' 0) + (lub (Eo g h))^[n] (tailTuple ε') = δ' := by
      rw [hn_eq, ← headTuple_def, headTuple_add_tailTuple]
    exact ⟨n, ⟨hn_pos, hn_ub⟩, (ε' 0, δ' 0),
      ⟨⟨hs₁_lt, ht₁_lt⟩, h0lt, hε'_decomp.symm ▸ hε', hδ'_decomp.symm ▸ hδ', hd_eq⟩,
      hε'_decomp, hδ'_decomp⟩

private def boundedLists (B : ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | k + 1 => (Finset.range B).biUnion fun a ↦ (boundedLists B k).image (a :: ·)

private theorem mem_boundedLists_iff {B : ℕ} :
    ∀ {k : ℕ} {l : List ℕ}, l ∈ boundedLists B k ↔ l.length = k ∧ ∀ x ∈ l, x < B
  | 0, l => by
    simp only [boundedLists, Finset.mem_singleton, List.length_eq_zero_iff]
    exact ⟨fun h ↦ ⟨h, by simp [h]⟩, fun ⟨h, _⟩ ↦ h⟩
  | k + 1, [] => by simp [boundedLists]
  | k + 1, a :: l => by
    simp only [boundedLists, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
      List.cons.injEq, List.length_cons, Nat.succ.injEq, List.mem_cons, forall_eq_or_imp]
    constructor
    · rintro ⟨a', ha', l', hl', rfl, rfl⟩
      obtain ⟨hlen, hall⟩ := mem_boundedLists_iff.mp hl'
      exact ⟨hlen, ha', hall⟩
    · rintro ⟨hlen, ha, hall⟩
      exact ⟨a, ha, l, mem_boundedLists_iff.mpr ⟨hlen, hall⟩, rfl, rfl⟩

/-- Unified finite set `V` of minimal colliding prefixes (`Finset (List ℕ)`), combining
`VCircuitSet g h G` when `h ≤ g` and `VChainSet g h G` when `g ≤ h - 1`. -/
noncomputable def vPrefixFinset (g h : ℕ) (G : ℕ → ℕ) : Finset (List ℕ) := by
  classical
  exact ((Finset.range 6).biUnion (boundedLists (max g h + 1))).filter fun v ↦
    (if h ≤ g then IsVCircuitForm g h v else IsVChainForm g h v) ∧
      HasCollision g h G (ofList v)

private theorem entry_lt_max_succ_of_eList {g h : ℕ} {v : List ℕ}
    (hv : IsEList g h v) (hg : 0 < g) (hh : 0 < h) :
    ∀ x ∈ v, x < max g h + 1 := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have hmem : ofList v ∈ E g h := by
    simpa using prependList_mem_e_of_isEList hv (zero_mem_ep hg hh)
  have hb := mem_nnb_iff.mp (mem_e_mem_nnb hmem) i
  rw [ofList_apply, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, baseBound_def] at hb
  dsimp at hb
  omega

/-- Membership characterization for `vPrefixFinset g h G`. -/
theorem mem_vPrefixFinset_iff {g h : ℕ} (hg : 0 < g) (hh : 0 < h) {G : ℕ → ℕ} {v : List ℕ} :
    v ∈ vPrefixFinset g h G ↔
      (if h ≤ g then IsVCircuitForm g h v else IsVChainForm g h v) ∧
        HasCollision g h G (ofList v) := by
  classical
  simp only [vPrefixFinset, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range,
    mem_boundedLists_iff]
  refine ⟨fun ⟨_, h⟩ ↦ h, fun ⟨hform, hcol⟩ ↦ ⟨?_, hform, hcol⟩⟩
  by_cases hle : h ≤ g
  · simp only [hle, ↓reduceIte] at hform
    obtain ⟨hvE, _, hv5⟩ := isVCircuitForm_props hform
    exact ⟨v.length, by omega, rfl, entry_lt_max_succ_of_eList hvE hg hh⟩
  · simp only [hle, ↓reduceIte] at hform
    obtain ⟨hvE, _, hv3⟩ := isVChainForm_props hform
    exact ⟨v.length, by omega, rfl, entry_lt_max_succ_of_eList hvE hg hh⟩

/-- Every `v ∈ vPrefixFinset g h G` (`0 < g`, `0 < h`) satisfies `IsEList g h v` and
`1 ≤ v.length ≤ 5`. -/
theorem vPrefixFinset_props {g h : ℕ} (hg : 0 < g) (hh : 0 < h) {G : ℕ → ℕ} {v : List ℕ}
    (hv : v ∈ vPrefixFinset g h G) :
    IsEList g h v ∧ 1 ≤ v.length ∧ v.length ≤ 5 := by
  have hform := ((mem_vPrefixFinset_iff hg hh).mp hv).1
  by_cases hle : h ≤ g
  · simp only [hle, ↓reduceIte] at hform
    obtain ⟨hvE, h4, h5⟩ := isVCircuitForm_props hform
    exact ⟨hvE, by omega, h5⟩
  · simp only [hle, ↓reduceIte] at hform
    obtain ⟨hvE, h2, h3⟩ := isVChainForm_props hform
    exact ⟨hvE, by omega, by omega⟩

/-- Prefix decompositions `prependList v w` (`v ∈ vPrefixFinset g h G`, `w ∈ Ep g h`) are
uniquely determined: `prependList v₁ w₁ = prependList v₂ w₂` implies `v₁ = v₂` and `w₁ = w₂`. -/
theorem vPrefixFinset_prepend_inj {g h : ℕ} (hg : 0 < g) (hh : 0 < h) {G : ℕ → ℕ}
    {v₁ v₂ : List ℕ} (hv₁ : v₁ ∈ vPrefixFinset g h G) (hv₂ : v₂ ∈ vPrefixFinset g h G)
    {w₁ w₂ : ℕ →₀ ℕ} (hw₁ : w₁ ∈ Ep g h) (hw₂ : w₂ ∈ Ep g h)
    (heq : prependList v₁ w₁ = prependList v₂ w₂) : v₁ = v₂ ∧ w₁ = w₂ := by
  have hf₁ := ((mem_vPrefixFinset_iff hg hh).mp hv₁).1
  have hf₂ := ((mem_vPrefixFinset_iff hg hh).mp hv₂).1
  by_cases hle : h ≤ g
  · simp only [hle, ↓reduceIte] at hf₁ hf₂
    exact vCircuitForm_prepend_inj hf₁ hf₂ hw₁ hw₂ heq
  · simp only [hle, ↓reduceIte] at hf₁ hf₂
    exact vChainForm_prepend_inj hf₁ hf₂ hw₁ hw₂ heq

/-- Unified classification theorem (`prop:V-circuit` + `prop:V-chain`): for all `0 < g`, `0 < h`,
`G ∈ HClass g h`, and `ε ∈ E g h`, `HasCollision g h G ε` holds iff `ε = prependList v w` for some
`v ∈ vPrefixFinset g h G` and `w ∈ Ep g h`. -/
theorem hasCollision_iff_exists_vPrefixFinset {g h : ℕ} (hg : 0 < g) (hh : 0 < h)
    {G : ℕ → ℕ} (hG : InHClass g h G) {ε : ℕ →₀ ℕ} (hε : ε ∈ E g h) :
    HasCollision g h G ε ↔
      ∃ v ∈ vPrefixFinset g h G, ∃ w ∈ Ep g h, ε = prependList v w := by
  by_cases hle : h ≤ g
  · rw [collision_iff_vCircuit hg hh hle hG hε]
    refine ⟨fun ⟨v, hv, w, hw, heq⟩ ↦ ⟨v, ?_, w, hw, heq⟩,
      fun ⟨v, hv, w, hw, heq⟩ ↦ ⟨v, ?_, w, hw, heq⟩⟩
    · rw [mem_vPrefixFinset_iff hg hh]; simp [hle, mem_vCircuitSet_iff.mp hv]
    · have hm := (mem_vPrefixFinset_iff hg hh).mp hv
      simp only [hle, ↓reduceIte] at hm
      exact mem_vCircuitSet_iff.mpr hm
  · rw [collision_iff_vChain hg hh (by omega) hG hε]
    refine ⟨fun ⟨v, hv, w, hw, heq⟩ ↦ ⟨v, ?_, w, hw, heq⟩,
      fun ⟨v, hv, w, hw, heq⟩ ↦ ⟨v, ?_, w, hw, heq⟩⟩
    · rw [mem_vPrefixFinset_iff hg hh]; simp [hle, mem_vChainSet_iff.mp hv]
    · have hm := (mem_vPrefixFinset_iff hg hh).mp hv
      simp only [hle, ↓reduceIte] at hm
      exact mem_vChainSet_iff.mpr hm

/-- `vPrefixFinset g h G = ∅` iff `G` has the unique expansion property on `E g h`. -/
theorem vPrefixFinset_eq_empty_iff {g h : ℕ} (hg : 0 < g) (hh : 0 < h)
    {G : ℕ → ℕ} (hG : InHClass g h G) :
    vPrefixFinset g h G = ∅ ↔ HasUniqueExpansion g h G := by
  rw [Finset.eq_empty_iff_forall_notMem, hasUniqueExpansion_iff_forall_not_hasCollision]
  constructor
  · intro hemp ε hε hcol
    obtain ⟨v, hv, _, _, _⟩ := (hasCollision_iff_exists_vPrefixFinset hg hh hG hε).mp hcol
    exact hemp v hv
  · intro hno v hv
    have hvE := (vPrefixFinset_props hg hh hv).1
    have hmem : ofList v ∈ E g h := by
      simpa using prependList_mem_e_of_isEList hvE (zero_mem_ep hg hh)
    exact hno (ofList v) hmem ((mem_vPrefixFinset_iff hg hh).mp hv).2

end Papers.arxiv_2609_06795
