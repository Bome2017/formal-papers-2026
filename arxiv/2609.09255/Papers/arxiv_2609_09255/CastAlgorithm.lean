module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meher Chaitanya, Cameron Musco, Aristides
   Gionis, "CAST: Canonical Approximate Schur Tree for Approximate Cholesky on Graphs",
   arXiv:2609.09255 (v1), https://arxiv.org/abs/2609.09255v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_09255.PruferSampling

/-!
# Vose's Alias Table, Iterative Prüfer Decoding, and Sequential `CAST-Chol` Elimination

Formalizes the `O(ρ d)` local Schur-tree sampler (`CAST-SchurTree`) and sequential approximate
Cholesky elimination algorithm (`CAST-Chol`) of `arXiv:2609.09255v1`.

## Main declarations
- `Papers.arxiv_2609_09255.AliasTable`, `Papers.arxiv_2609_09255.buildAliasTable`,
  `Papers.arxiv_2609_09255.aliasMarginalProb_buildAliasTable`,
  `Papers.arxiv_2609_09255.hierarchicalSymbolProb`: Vose's Robin Hood alias table and copy law.
- `Papers.arxiv_2609_09255.pruferIterativeDecodeEdges`,
  `Papers.arxiv_2609_09255.toFinset_pruferIterativeDecodeEdges`,
  `Papers.arxiv_2609_09255.castContractEdgeList`,
  `Papers.arxiv_2609_09255.castSchurTree_exact_and_cost`: iterative Prüfer decoder, single-pass
  contraction, and exactness/work/space bounds.
- `Papers.arxiv_2609_09255.PivotStar`, `Papers.arxiv_2609_09255.castPivotStepLaplacian`,
  `Papers.arxiv_2609_09255.castPivotStepNetwork`, `Papers.arxiv_2609_09255.castCholEliminate`,
  `Papers.arxiv_2609_09255.sum_castPivotWork_le`: sequential `CAST-Chol` pivot elimination.

## Source correspondence
- `Preprint.tex` (`arXiv:2609.09255v1`): `\label{sec:prufer}`
  (`§3.2, L466–501`), `\label{prop:cost}` (`Proposition 3.1, L481–490`),
  `\label{alg:cast-schur-tree}` (`Algorithm 1, L525–551`), `\label{alg:CAST}` (`L510–524, 553–574`),
  `\label{app:prufer-background}` (`L1190–1196`), `\label{app:prop_cost}` (`L1269–1308`).

## Formalization Notes
None.
-/

public section
namespace Papers.arxiv_2609_09255
open Matrix SimpleGraph ElectricalNetwork Function
open scoped BigOperators

/-! ### 1. Vose's Alias Table and Hierarchical Auxiliary-Copy Sampling -/

section AliasTable
/-- Vose alias table over `d` buckets for `O(1)` discrete categorical sampling. -/
@[ext] structure AliasTable (d : ℕ) where
  /-- Primary acceptance threshold `prob b ∈ [0, 1]` for bucket `b : Fin d`. -/
  prob : Fin d → ℝ
  /-- Fallback alias index `aliasIdx b : Fin d` returned when `u ≥ prob b`. -/
  aliasIdx : Fin d → Fin d
/-- Single `O(1)` draw from `tbl : AliasTable d` given uniform bucket `b` and `u ∈ [0, 1)`. -/
noncomputable def aliasSample {d : ℕ} (tbl : AliasTable d) (b : Fin d) (u : ℝ) : Fin d :=
  if u < tbl.prob b then b else tbl.aliasIdx b
/-- Exact marginal probability of outputting `i : Fin d` from `tbl : AliasTable d`. -/
noncomputable def aliasMarginalProb {d : ℕ} (tbl : AliasTable d) (i : Fin d) : ℝ :=
  (1 / (d : ℝ)) * (tbl.prob i + ∑ b ∈ Finset.univ.filter (fun b ↦ tbl.aliasIdx b = i),
    (1 - tbl.prob b))
private structure AliasLoopState (d : ℕ) where
  (active : Finset (Fin d)) (q prob : Fin d → ℝ) (aliasIdx : Fin d → Fin d)
private noncomputable def aliasLoopStep {d : ℕ} (st : AliasLoopState d) : AliasLoopState d :=
  if h2 : 2 ≤ st.active.card then
    have hne : st.active.Nonempty := Finset.card_pos.mp (by omega)
    let s := (Finset.exists_min_image st.active st.q hne).choose; let rest := st.active.erase s
    have hrc : rest.card + 1 = st.active.card :=
      Finset.card_erase_add_one (Finset.exists_min_image st.active st.q hne).choose_spec.1
    let l := (Finset.exists_max_image rest st.q (Finset.card_pos.mp (by omega))).choose
    ⟨rest, update st.q l (st.q l + st.q s - 1), update st.prob s (st.q s), update st.aliasIdx s l⟩
  else st
private noncomputable def aliasLoopRun {d : ℕ} : ℕ → AliasLoopState d → AliasLoopState d
  | 0, st => st | t + 1, st => aliasLoopRun t (aliasLoopStep st)
private def AliasLoopInv {d : ℕ} (q₀ : Fin d → ℝ) (t : ℕ) (st : AliasLoopState d) : Prop :=
  st.active.card + t = d ∧ (∀ j ∈ st.active, 0 ≤ st.q j) ∧
  (∑ j ∈ st.active, st.q j) = (st.active.card : ℝ) ∧
  (∀ b : Fin d, b ∉ st.active → 0 ≤ st.prob b ∧ st.prob b ≤ 1) ∧
  ∀ i : Fin d, (if i ∈ st.active then st.q i else st.prob i) +
    ∑ b ∈ (Finset.univ \ st.active).filter (fun b ↦ st.aliasIdx b = i), (1 - st.prob b) = q₀ i
private lemma aliasLoopStep_preserves {d : ℕ} {q₀ : Fin d → ℝ} {t : ℕ} (ht : t + 1 < d)
    {st : AliasLoopState d} (hinv : AliasLoopInv q₀ t st) :
    AliasLoopInv q₀ (t + 1) (aliasLoopStep st) := by
  obtain ⟨hcard, hq_nn, hq_sum, hprob_icc, hmass⟩ := hinv
  have h2 : 2 ≤ st.active.card := by omega
  have hne : st.active.Nonempty := Finset.card_pos.mp (by omega)
  let s := (Finset.exists_min_image st.active st.q hne).choose
  obtain ⟨hs_mem, hs_min⟩ := (Finset.exists_min_image st.active st.q hne).choose_spec
  let rest := st.active.erase s
  have hrc : rest.card + 1 = st.active.card := Finset.card_erase_add_one hs_mem
  have hrest : rest.Nonempty := Finset.card_pos.mp (by omega)
  let l := (Finset.exists_max_image rest st.q hrest).choose
  obtain ⟨hl_in, hl_max⟩ := (Finset.exists_max_image rest st.q hrest).choose_spec
  have ⟨hl_ne_s, hl_act⟩ := Finset.mem_erase.mp hl_in
  have hc_pos : (0 : ℝ) < st.active.card := Nat.cast_pos.mpr (by omega)
  have hqs_le : st.q s ≤ 1 := by
    have : (st.active.card : ℝ) * st.q s ≤ ∑ j ∈ st.active, st.q j := by
      simpa [nsmul_eq_mul] using Finset.sum_le_sum fun j hj ↦ hs_min j hj
    nlinarith [hq_sum]
  have hql_ge : 1 ≤ st.q l := by
    have : (∑ x ∈ st.active, st.q x) ≤ (st.active.card : ℝ) * st.q l := by
      simpa [nsmul_eq_mul] using Finset.sum_le_sum fun x hx ↦
        if hxs : x = s then hxs ▸ hs_min l hl_act else hl_max x (Finset.mem_erase.mpr ⟨hxs, hx⟩)
    nlinarith [hq_sum]
  rw [show aliasLoopStep st = ⟨rest, update st.q l (st.q l + st.q s - 1),
    update st.prob s (st.q s), update st.aliasIdx s l⟩ from dite_eq_left h2]
  dsimp only [AliasLoopInv]; refine ⟨by omega, fun j hj ↦ ?_, ?_, fun b hb ↦ ?_, fun i ↦ ?_⟩
  · by_cases hjl : j = l
    · rw [hjl, update_self]; linarith [hq_nn s hs_mem]
    · rw [update_of_ne hjl]; exact hq_nn j (Finset.mem_of_mem_erase hj)
  · rw [← Finset.add_sum_erase rest _ hl_in, update_self,
      Finset.sum_congr rfl fun j hj ↦ update_of_ne (Finset.ne_of_mem_erase hj) _ _]
    have : (st.active.card : ℝ) = (rest.card : ℝ) + 1 := by exact_mod_cast hrc.symm
    linarith [Finset.add_sum_erase rest st.q hl_in, Finset.add_sum_erase st.active st.q hs_mem]
  · by_cases hbs : b = s
    · rw [hbs, update_self]; exact ⟨hq_nn s hs_mem, hqs_le⟩
    · rw [update_of_ne hbs]; exact hprob_icc b fun hba ↦ hb (Finset.mem_erase.mpr ⟨hbs, hba⟩)
  · have hsdiff : Finset.univ \ rest = insert s (Finset.univ \ st.active) := by
      ext x; by_cases hxs : x = s <;> simp [rest, hxs]
    have hs_not : s ∉ Finset.univ \ st.active := fun h ↦ (Finset.mem_sdiff.mp h).2 hs_mem
    rw [Finset.sum_filter, hsdiff, Finset.sum_insert hs_not]; simp only [update_self]
    rw [show (∑ x ∈ Finset.univ \ st.active,
        if update st.aliasIdx s l x = i then 1 - update st.prob s (st.q s) x else 0) =
        ∑ x ∈ (Finset.univ \ st.active).filter (fun b ↦ st.aliasIdx b = i), (1 - st.prob x) by
      rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun x hx ↦ by
        simp only [update_of_ne (fun h : x = s ↦ hs_not (h ▸ hx))]]
    have hm := hmass i; by_cases his : i = s
    · subst his; rw [ite_eq_right (Finset.notMem_erase s st.active), update_self,
        ite_eq_right hl_ne_s]; rw [ite_eq_left hs_mem] at hm; linarith
    · by_cases hil : i = l
      · subst hil; rw [ite_eq_left hl_in, update_self, ite_eq_left rfl]
        rw [ite_eq_left hl_act] at hm; linarith
      · rw [ite_eq_right (Ne.symm hil), update_of_ne his]; by_cases hia : i ∈ st.active
        · rw [ite_eq_left (Finset.mem_erase.mpr ⟨his, hia⟩), update_of_ne hil]
          rw [ite_eq_left hia] at hm; linarith
        · rw [ite_eq_right (fun h ↦ hia (Finset.mem_of_mem_erase h))]
          rw [ite_eq_right hia] at hm; linarith
private lemma aliasLoopRun_inv {d : ℕ} {q₀ : Fin d → ℝ} : ∀ (k t : ℕ), t + k < d →
    ∀ {st : AliasLoopState d}, AliasLoopInv q₀ t st → AliasLoopInv q₀ (t + k) (aliasLoopRun k st)
  | 0, _, _, _, hinv => hinv
  | k + 1, t, _, _, hinv => by
    rw [aliasLoopRun, show t + (k + 1) = (t + 1) + k by omega]
    exact aliasLoopRun_inv k (t + 1) (by omega) (aliasLoopStep_preserves (by omega) hinv)
private noncomputable def aliasInitState {d : ℕ} (hd : 1 ≤ d) (a : Fin d → ℝ) : AliasLoopState d :=
  ⟨Finset.univ, fun i ↦ (d : ℝ) * a i / weightSum a, fun _ ↦ 0, fun _ ↦ ⟨0, hd⟩⟩
/-- Constructs `AliasTable d` for positive weights `a : Fin d → ℝ` (`1 ≤ d`) via `d - 1` Robin Hood
steps of Vose's alias method, setting probability `1` on the last remaining bucket. -/
noncomputable def buildAliasTable {d : ℕ} (hd : 1 ≤ d) (a : Fin d → ℝ) : AliasTable d :=
  let final := aliasLoopRun (d - 1) (aliasInitState hd a)
  ⟨fun b ↦ if b ∈ final.active then 1 else final.prob b, final.aliasIdx⟩
private lemma buildAliasTable_spec {d : ℕ} (hd : 1 ≤ d) {a : Fin d → ℝ} (ha : ∀ i, 0 < a i) :
    (∀ b : Fin d, 0 ≤ (buildAliasTable hd a).prob b ∧ (buildAliasTable hd a).prob b ≤ 1) ∧
      ∀ i : Fin d, aliasMarginalProb (buildAliasTable hd a) i = a i / weightSum a := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩; have hW : 0 < weightSum a := weightSum_pos ha
  have hinit : AliasLoopInv (aliasInitState hd a).q 0 (aliasInitState hd a) :=
    ⟨by simp [aliasInitState],
      fun j _ ↦ div_nonneg (mul_nonneg (Nat.cast_nonneg d) (ha j).le) hW.le, by
        simp only [aliasInitState, div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum,
          ← weightSum_def, mul_assoc, mul_inv_cancel₀ hW.ne', mul_one, Finset.card_univ,
          Fintype.card_fin],
      fun b hb ↦ absurd (Finset.mem_univ b) hb, fun i ↦ by simp [aliasInitState]⟩
  let final := aliasLoopRun (d - 1) (aliasInitState hd a)
  have hinv : AliasLoopInv (aliasInitState hd a).q (0 + (d - 1)) final :=
    aliasLoopRun_inv (d - 1) 0 (by omega) hinit
  obtain ⟨hcard, _, hq_sum, hprob, hmass⟩ := hinv
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp (by omega : final.active.card = 1)
  have hqu : final.q u = 1 := by
    rw [hu, Finset.sum_singleton, Finset.card_singleton, Nat.cast_one] at hq_sum; exact hq_sum
  refine ⟨fun b ↦ ?_, fun i ↦ ?_⟩
  · rw [buildAliasTable]; dsimp only; by_cases hb : b ∈ final.active
    · rw [ite_eq_left hb]; exact ⟨zero_le_one, le_rfl⟩
    · rw [ite_eq_right hb]; exact hprob b hb
  · have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [aliasMarginalProb, buildAliasTable]; dsimp only
    have h1 : (if i ∈ final.active then (1 : ℝ) else final.prob i) =
        if i ∈ final.active then final.q i else final.prob i := by
      by_cases hi : i ∈ final.active
      · have hiu : i = u := Finset.mem_singleton.mp (by rwa [← hu])
        rw [ite_eq_left hi, ite_eq_left hi, hiu, hqu]
      · rw [ite_eq_right hi, ite_eq_right hi]
    have h2 : (∑ b ∈ Finset.univ.filter (fun b ↦ final.aliasIdx b = i),
        (1 - if b ∈ final.active then (1 : ℝ) else final.prob b)) =
        ∑ b ∈ (Finset.univ \ final.active).filter (fun b ↦ final.aliasIdx b = i),
          (1 - final.prob b) := by
      rw [← Finset.sum_subset (fun b hb ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ b,
          (Finset.mem_filter.mp hb).2⟩)]
      · exact Finset.sum_congr rfl fun b hb ↦ by
          rw [ite_eq_right (Finset.mem_sdiff.mp (Finset.mem_filter.mp hb).1).2]
      · intro b hb hnot; rw [ite_eq_left (by_contra fun hna ↦ hnot (Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hna⟩, (Finset.mem_filter.mp hb).2⟩)), sub_self]
    have hmi : (if i ∈ final.active then final.q i else final.prob i) +
        ∑ b ∈ (Finset.univ \ final.active).filter (fun b ↦ final.aliasIdx b = i),
          (1 - final.prob b) = (d : ℝ) * a i / weightSum a := hmass i
    rw [h1, h2, hmi]; field_simp [hd0]
/-- Every bucket acceptance probability in `buildAliasTable hd a` lies in `[0, 1]` when `a > 0`. -/
theorem buildAliasTable_prob_mem_Icc {d : ℕ} (hd : 1 ≤ d) {a : Fin d → ℝ} (ha : ∀ i, 0 < a i)
    (b : Fin d) : 0 ≤ (buildAliasTable hd a).prob b ∧ (buildAliasTable hd a).prob b ≤ 1 :=
  (buildAliasTable_spec hd ha).1 b
/-- Vose's alias table reproduces the exact target distribution `a i / weightSum a` for `a > 0`. -/
theorem aliasMarginalProb_buildAliasTable {d : ℕ} (hd : 1 ≤ d) {a : Fin d → ℝ} (ha : ∀ i, 0 < a i)
    (i : Fin d) : aliasMarginalProb (buildAliasTable hd a) i = a i / weightSum a :=
  (buildAliasTable_spec hd ha).2 i
/-- Joint probability mass of drawing `p = (i, k) : AuxVertex d ρ` via `buildAliasTable` and `k`. -/
noncomputable def hierarchicalSymbolProb {d ρ : ℕ} (a : Fin d → ℝ) (p : AuxVertex d ρ) : ℝ :=
  aliasMarginalProb (buildAliasTable (Nat.succ_le_of_lt (Fin.pos p.1)) a) (auxTerminal p) *
    (1 / (ρ : ℝ))
/-- Hierarchical marginal identity `hierarchicalSymbolProb a (i, k) = c_{(i, k)} / weightSum a`. -/
theorem hierarchicalSymbolProb_mk_eq {d ρ : ℕ} {a : Fin d → ℝ} (ha : ∀ j : Fin d, 0 < a j)
    (i : Fin d) (k : Fin ρ) :
    hierarchicalSymbolProb (ρ := ρ) a (i, k) = auxConductance a (i, k) / weightSum a := by
  rw [hierarchicalSymbolProb, auxTerminal_mk,
    aliasMarginalProb_buildAliasTable (Nat.succ_le_of_lt (Fin.pos i)) ha i, auxConductance_def]
  ring
/-- For `1 ≤ ρ` and `a > 0`, `n` independent hierarchical draws follow `pruferSeqProb`. -/
theorem prod_hierarchicalSymbolProb_eq_pruferSeqProb {d ρ n : ℕ} (hρ : 1 ≤ ρ)
    {a : Fin d → ℝ} (ha : ∀ i : Fin d, 0 < a i) (S : Fin n → AuxVertex d ρ) :
    (∏ t : Fin n, hierarchicalSymbolProb a (S t)) = pruferSeqProb (auxConductance a) S := by
  rw [pruferSeqProb_def, weightSum_auxConductance hρ a]
  exact Finset.prod_congr rfl fun t _ ↦ by
    rcases S t with ⟨i, k⟩; exact hierarchicalSymbolProb_mk_eq ha i k
end AliasTable

/-! ### 2. Iterative Degree-Array Prüfer Decoder and Single-Pass Contraction -/

section IterativePruferAndContraction
/-- Initial degree counter `r_p = 1 + |{t : Fin n | S t = p}|` for iterative Prüfer decoding. -/
def pruferInitDeg {n : ℕ} (S : Fin n → Fin (n + 2)) (p : Fin (n + 2)) : ℕ :=
  1 + (Finset.univ.filter (fun t : Fin n ↦ S t = p)).card
/-- One step of iterative Prüfer decoding: pairs least `ℓ` (`r ℓ = 1`) with `s` and updates `r`. -/
def pruferDecodeStep {n : ℕ} (r : Fin (n + 2) → ℕ) (s : Fin (n + 2)) :
    (Fin (n + 2) → ℕ) × Sym2 (Fin (n + 2)) :=
  let ones := (Finset.univ : Finset (Fin (n + 2))).filter (fun v ↦ r v = 1)
  let ℓ : Fin (n + 2) := if h : ones.Nonempty then ones.min' h else 0
  (fun v ↦ if v = ℓ then 0 else if v = s then r s - 1 else r v, s(ℓ, s))
/-- State `(r_k, edges_k)` after `k` steps (`k ≤ n`) of iterative Prüfer decoding on `S`. -/
def pruferDecodeState {n : ℕ} (S : Fin n → Fin (n + 2)) :
    (k : ℕ) → k ≤ n → (Fin (n + 2) → ℕ) × List (Sym2 (Fin (n + 2)))
  | 0, _ => (pruferInitDeg S, [])
  | k + 1, hk =>
    let prev := pruferDecodeState S k (Nat.le_of_succ_le hk)
    let step := pruferDecodeStep prev.1 (S ⟨k, hk⟩); (step.1, prev.2 ++ [step.2])
/-- Executable iterative degree-decrement Prüfer decoder returning the `n + 1` edges of `S`. -/
def pruferIterativeDecodeEdges {n : ℕ} (S : Fin n → Fin (n + 2)) : List (Sym2 (Fin (n + 2))) :=
  let final := pruferDecodeState S n le_rfl
  let ones := (Finset.univ : Finset (Fin (n + 2))).filter (fun v ↦ final.1 v = 1)
  final.2 ++ [if h : ones.Nonempty then s(ones.min' h, ones.max' h) else s(0, 0)]
private lemma existsUnique_rem_adj_of_not_in_suffix {n : ℕ} (S : Fin n → Fin (n + 2)) (idx : Fin n)
    {v : Fin (n + 2)}
    (hv_rem : ∀ j : Fin n, j < idx → pruferLeafSeq (ofPruferCode S) (isTree_ofPruferCode S) j ≠ v)
    (hv_suf : ∀ m : Fin n, idx ≤ m → S m ≠ v) : ∃! w : Fin (n + 2), (∀ j : Fin n, j < idx →
      pruferLeafSeq (ofPruferCode S) (isTree_ofPruferCode S) j ≠ w) ∧ (ofPruferCode S).Adj v w := by
  classical
  let T := ofPruferCode S; let hT := isTree_ofPruferCode S; let ℓ := pruferLeafSeq T hT
  have hcode : pruferCode T hT = S := pruferCode_ofPruferCode S
  set Nall := (Finset.univ : Finset (Fin (n + 2))).filter (T.Adj v)
  set Nrem := Nall.filter (fun w ↦ ∀ j : Fin n, j < idx → ℓ j ≠ w)
  set Ndel := Nall.filter (fun w ↦ ¬ ∀ j : Fin n, j < idx → ℓ j ≠ w)
  have hpart : Nrem.card + Ndel.card = T.degree v := by
    rw [Finset.card_filter_add_card_filter_not, ← T.card_neighborFinset_eq_degree]
    congr 1; ext w; simp [Nall, mem_neighborFinset]
  have hdel_eq : Ndel = (Finset.univ.filter (fun j : Fin n ↦ j < idx ∧ S j = v)).image ℓ := by
    ext w; simp only [Ndel, Nall, Finset.mem_filter, Finset.mem_univ, true_and, not_forall,
      Classical.not_not, Finset.mem_image]
    refine ⟨fun ⟨hadj, j, hj, hjw⟩ ↦ ⟨j, ⟨hj, ?_⟩, hjw⟩, fun ⟨j, ⟨hj, hSj⟩, hjw⟩ ↦
      ⟨by rw [← hjw, ← hSj, ← hcode]; exact (pruferLeafSeq_adj_pruferCode T hT j).symm, j, hj, hjw⟩⟩
    have hc := (pruferCode_def T hT j v).mp ⟨fun i hi ↦ hv_rem i (lt_trans hi hj),
      by rw [show pruferLeafSeq T hT j = w from hjw]; exact hadj.symm⟩
    rw [hcode] at hc; exact hc.symm
  have hdel_card : Ndel.card = (Finset.univ.filter (fun j : Fin n ↦ S j = v)).card := by
    rw [hdel_eq, Finset.card_image_of_injective _ (pruferLeafSeq_injective T hT)]
    congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    exact fun hSj ↦ lt_of_not_ge fun hge ↦ hv_suf j hge hSj
  have hdeg : T.degree v = (Finset.univ.filter (fun j : Fin n ↦ S j = v)).card + 1 := by
    simpa [hcode] using degree_eq_card_pruferCode_add_one T hT v
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (by omega : Nrem.card = 1)
  have hw_mem : ∀ u, u ∈ Nrem ↔ (∀ j : Fin n, j < idx → ℓ j ≠ u) ∧ T.Adj v u := fun u ↦ by
    simp [Nrem, Nall, and_comm]
  exact ⟨w, (hw_mem w).mp (hw ▸ Finset.mem_singleton_self w),
    fun u hu ↦ Finset.mem_singleton.mp (hw ▸ (hw_mem u).mpr hu)⟩
private lemma pruferDecodeState_invariant {n : ℕ} (S : Fin n → Fin (n + 2)) (k : ℕ) (hk : k ≤ n) :
    let T := ofPruferCode S; let hT := isTree_ofPruferCode S; let ℓ := pruferLeafSeq T hT
    (∀ v : Fin (n + 2), (pruferDecodeState S k hk).1 v = if ∃ j : Fin n, j.1 < k ∧ ℓ j = v then 0
      else 1 + (Finset.univ.filter (fun m : Fin n ↦ k ≤ m.1 ∧ S m = v)).card) ∧
    (pruferDecodeState S k hk).2 = List.ofFn (fun i : Fin k ↦
      s(ℓ ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩, S ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩)) := by
  intro T hT ℓ; have hcode : pruferCode T hT = S := pruferCode_ofPruferCode S
  induction k with
  | zero => exact ⟨fun v ↦ by simp [pruferDecodeState, pruferInitDeg], by simp [pruferDecodeState]⟩
  | succ k ih =>
    obtain ⟨ih_r, ih_es⟩ := ih (Nat.le_of_succ_le hk); let idx : Fin n := ⟨k, hk⟩
    set r_k := (pruferDecodeState S k (Nat.le_of_succ_le hk)).1
    set ones := (Finset.univ : Finset (Fin (n + 2))).filter (fun v ↦ r_k v = 1)
    have hones_iff : ∀ v : Fin (n + 2), v ∈ ones ↔
        (∀ j : Fin n, j < idx → ℓ j ≠ v) ∧ (∀ m : Fin n, idx ≤ m → S m ≠ v) := fun v ↦ by
      rw [Finset.mem_filter, ih_r v]; simp only [Finset.mem_univ, true_and, Fin.lt_def, Fin.le_def]
      by_cases hex : ∃ j : Fin n, j.1 < k ∧ ℓ j = v
      · simp only [hex, ↓reduceIte, zero_ne_one, false_iff, not_and]
        intro hall; obtain ⟨j, hj, hjv⟩ := hex; exact absurd hjv (hall j hj)
      · simp only [hex, ↓reduceIte]; push Not at hex
        refine ⟨fun h1 ↦ ⟨hex, fun m hm hSm ↦ ?_⟩, fun ⟨_, hsuf⟩ ↦ ?_⟩
        · have hpos : 0 < (Finset.univ.filter (fun m : Fin n ↦ k ≤ m.1 ∧ S m = v)).card :=
            Finset.card_pos.mpr ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm, hSm⟩⟩; omega
        · rw [Finset.filter_eq_empty_iff.mpr fun m _ ⟨hm, hSm⟩ ↦ hsuf m hm hSm, Finset.card_empty]
    have hℓ_mem : ℓ idx ∈ ones := (hones_iff (ℓ idx)).mpr ⟨(pruferLeafSeq_def T hT idx).1.1,
      fun m hm ↦ by rw [← hcode]; exact pruferCode_ne_pruferLeafSeq_of_le T hT hm⟩
    have hne : ones.Nonempty := ⟨ℓ idx, hℓ_mem⟩
    have hmin_eq : ones.min' hne = ℓ idx := le_antisymm (Finset.min'_le ones (ℓ idx) hℓ_mem)
      (Finset.le_min' ones hne (ℓ idx) fun v hv ↦ (pruferLeafSeq_def T hT idx).2
        ⟨((hones_iff v).mp hv).1, existsUnique_rem_adj_of_not_in_suffix S idx
          ((hones_iff v).mp hv).1 ((hones_iff v).mp hv).2⟩)
    refine ⟨fun v ↦ ?_, ?_⟩
    · change (if v = (if h : ones.Nonempty then ones.min' h else 0) then 0
        else if v = S idx then r_k (S idx) - 1 else r_k v) = _
      rw [dite_eq_left hne, hmin_eq]; by_cases hvℓ : v = ℓ idx
      · subst hvℓ; simp only [show ∃ j : Fin n, j.1 < k + 1 ∧ ℓ j = ℓ idx from
          ⟨idx, Nat.lt_succ_self k, rfl⟩, ↓reduceIte]
      · simp only [hvℓ, ↓reduceIte]
        have hex_iff : (∃ j : Fin n, j.1 < k + 1 ∧ ℓ j = v) ↔ (∃ j : Fin n, j.1 < k ∧ ℓ j = v) :=
          ⟨fun ⟨j, hj, hjv⟩ ↦ (eq_or_lt_of_le (Nat.le_of_lt_succ hj)).elim
            (fun hjk ↦ absurd hjv.symm ((Fin.ext hjk : j = idx) ▸ hvℓ)) (fun hjk ↦ ⟨j, hjk, hjv⟩),
            fun ⟨j, hj, hjv⟩ ↦ ⟨j, Nat.lt_succ_of_lt hj, hjv⟩⟩
        by_cases hvS : v = S idx
        · subst hvS
          have hno : ¬ ∃ j : Fin n, j.1 < k ∧ ℓ j = S idx := fun ⟨j, hj, hjS⟩ ↦ by
            have hc := (pruferCode_def T hT idx (pruferCode T hT idx)).mpr rfl
            rw [hcode] at hc; exact hc.1 j hj hjS
          rw [ite_eq_left rfl, ih_r (S idx), ite_eq_right hno, ite_eq_right (mt hex_iff.mp hno)]
          have hc := Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨Finset.mem_univ idx, le_rfl,
            rfl⟩ : idx ∈ Finset.univ.filter (fun m : Fin n ↦ k ≤ m.1 ∧ S m = S idx))
          rw [show (Finset.univ.filter (fun m : Fin n ↦ k ≤ m.1 ∧ S m = S idx)).erase idx =
            Finset.univ.filter (fun m : Fin n ↦ k + 1 ≤ m.1 ∧ S m = S idx) by
              ext m; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨fun ⟨hne_m, hkm, hSm⟩ ↦
                ⟨by have : m.1 ≠ k := fun h ↦ hne_m (Fin.ext h); omega, hSm⟩,
                fun ⟨hkm, hSm⟩ ↦ ⟨fun h ↦ by subst h; exact Nat.not_succ_le_self k hkm,
                  by omega, hSm⟩⟩] at hc; omega
        · rw [ite_eq_right hvS, ih_r v]; simp only [hex_iff]; split_ifs with hex <;> [rfl; skip]
          congr 2; ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact and_congr_left fun hSm ↦ by
            have : m.1 ≠ k := fun h ↦ hvS (hSm.symm.trans (congrArg S (Fin.ext h))); omega
    · change (pruferDecodeState S k (Nat.le_of_succ_le hk)).2 ++
          [s(if h : ones.Nonempty then ones.min' h else 0, S idx)] = _
      rw [ih_es, dite_eq_left hne, hmin_eq]; refine List.ext_getElem (by simp) fun j hj1 _ ↦ ?_
      simp only [List.length_append, List.length_ofFn, List.length_singleton] at hj1
      by_cases hjk : j < k
      · rw [List.getElem_append_left (by simpa using hjk), List.getElem_ofFn, List.getElem_ofFn]
      · obtain rfl : j = k := by omega
        rw [List.getElem_append_right (by simp), List.getElem_ofFn]; simp [idx]
private lemma pruferIterativeDecodeEdges_eq_map {n : ℕ} (S : Fin n → Fin (n + 2)) :
    pruferIterativeDecodeEdges S = ((List.finRange n).map Sum.inl ++ [Sum.inr ()]).map
      (fun x ↦ (pruferEdgeEquiv (ofPruferCode S) (isTree_ofPruferCode S) x).1) := by
  let T := ofPruferCode S; let hT := isTree_ofPruferCode S; let ℓ := pruferLeafSeq T hT
  have hcode : pruferCode T hT = S := pruferCode_ofPruferCode S
  obtain ⟨hr, hes⟩ := pruferDecodeState_invariant S n le_rfl
  obtain ⟨u₀, u₁, hu_edge⟩ : ∃ u₀ u₁, s(u₀, u₁) = pruferLastEdge T hT := by
    induction pruferLastEdge T hT using Sym2.ind with | _ a b => exact ⟨a, b, rfl⟩
  obtain ⟨hu_ne, hu₀, hu₁⟩ := (pruferLastEdge_def T hT u₀ u₁).mp hu_edge
  set ones := (Finset.univ : Finset (Fin (n + 2))).filter
    (fun v ↦ (pruferDecodeState S n le_rfl).1 v = 1)
  have hones_sdiff : ones = Finset.univ \ Finset.univ.image ℓ := by
    ext v; simp only [ones, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_image, not_exists, hr v]
    rw [Finset.filter_eq_empty_iff.mpr (fun m _ ⟨hm, _⟩ ↦ by omega), Finset.card_empty, add_zero]
    split_ifs with hex <;> [obtain ⟨j, _, hjv⟩ := hex; push Not at hex]
    · simp only [false_iff]; push Not; exact ⟨j, hjv⟩
    · simp only [true_iff]; exact fun j ↦ hex j j.2
  have hones_card : ones.card = 2 := by
    have hc := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (Finset.univ.image ℓ))
    rw [← hones_sdiff, Finset.card_image_of_injective _ (pruferLeafSeq_injective T hT),
      Finset.card_univ, Fintype.card_fin, Finset.card_univ, Fintype.card_fin] at hc; omega
  have hones_eq : ones = {u₀, u₁} := (Finset.eq_of_subset_of_card_le (fun x hx ↦ by
    rw [hones_sdiff, Finset.mem_sdiff]; refine ⟨Finset.mem_univ _, fun h ↦ ?_⟩
    obtain ⟨j, _, hjx⟩ := Finset.mem_image.mp h
    exact (Finset.mem_insert.mp hx).elim (fun h0 ↦ hu₀ ⟨j, hjx.trans h0⟩)
      (fun h1 ↦ hu₁ ⟨j, hjx.trans (Finset.mem_singleton.mp h1)⟩))
    (by rw [Finset.card_pair hu_ne, hones_card])).symm
  have hne : ones.Nonempty := ⟨u₀, hones_eq ▸ Finset.mem_insert_self u₀ {u₁}⟩
  have hpair : s(ones.min' hne, ones.max' hne) = pruferLastEdge T hT := by
    have hp : ({u₀, u₁} : Finset _).Nonempty := Finset.insert_nonempty u₀ {u₁}
    rw [show s(ones.min' hne, ones.max' hne) = s(({u₀, u₁} : Finset _).min' hp,
      ({u₀, u₁} : Finset _).max' hp) by simp only [hones_eq],
      Finset.min'_insert u₀ {u₁} (Finset.singleton_nonempty u₁), Finset.min'_singleton,
      Finset.max'_insert u₀ {u₁} (Finset.singleton_nonempty u₁), Finset.max'_singleton]
    rcases lt_or_gt_of_ne hu_ne with hlt | hlt
    · rw [min_eq_left hlt.le, max_eq_right hlt.le, hu_edge]
    · rw [min_eq_right hlt.le, max_eq_left hlt.le, Sym2.eq_swap, hu_edge]
  change (pruferDecodeState S n le_rfl).2 ++
      [if h : ones.Nonempty then s(ones.min' h, ones.max' h) else s(0, 0)] =
    ((List.finRange n).map Sum.inl ++ [Sum.inr ()]).map (fun x ↦ (pruferEdgeEquiv T hT x).1)
  rw [hes, dite_eq_left hne, hpair, List.map_append, List.map_map, List.map_singleton,
    congrArg Subtype.val (pruferEdgeEquiv_inr T hT), List.ofFn_eq_map]
  congr 1; refine List.map_congr_left fun i _ ↦ ?_
  have hk := congrArg Subtype.val (pruferEdgeEquiv_inl T hT i)
  dsimp only [Function.comp_apply] at hk ⊢; rw [hk, hcode]
/-- The iterative degree-array Prüfer decoder outputs `n + 1` edges on `Fin (n + 2)`. -/
theorem length_pruferIterativeDecodeEdges {n : ℕ} (S : Fin n → Fin (n + 2)) :
    (pruferIterativeDecodeEdges S).length = n + 1 := by simp [pruferIterativeDecodeEdges_eq_map]
/-- The edge list returned by `pruferIterativeDecodeEdges S` has no duplicate edges. -/
theorem nodup_pruferIterativeDecodeEdges {n : ℕ} (S : Fin n → Fin (n + 2)) :
    (pruferIterativeDecodeEdges S).Nodup := by
  rw [pruferIterativeDecodeEdges_eq_map, List.nodup_map_iff
    (fun x y h ↦ (pruferEdgeEquiv _ _).injective (Subtype.ext h)), List.nodup_append]
  exact ⟨(List.nodup_finRange n).map Sum.inl_injective, List.nodup_singleton _, fun x hx y hy h ↦ by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; rw [List.mem_singleton.mp hy] at h; cases h⟩
private lemma mem_pruferIterativeDecodeEdges_iff {n : ℕ} (S : Fin n → Fin (n + 2))
    (e : Sym2 (Fin (n + 2))) : e ∈ pruferIterativeDecodeEdges S ↔ e ∈ (ofPruferCode S).edgeSet := by
  rw [pruferIterativeDecodeEdges_eq_map, List.mem_map]
  refine ⟨fun ⟨x, _, hx⟩ ↦ hx ▸ (pruferEdgeEquiv _ _ x).2, fun he ↦ ⟨(pruferEdgeEquiv _ _).symm
    ⟨e, he⟩, ?_, congrArg Subtype.val ((pruferEdgeEquiv _ _).apply_symm_apply ⟨e, he⟩)⟩⟩
  rcases (pruferEdgeEquiv (ofPruferCode S) (isTree_ofPruferCode S)).symm ⟨e, he⟩ with i | ⟨⟩ <;>
    simp
/-- `pruferIterativeDecodeEdges S` reconstructs `(SimpleGraph.ofPruferCode S).edgeFinset`. -/
theorem toFinset_pruferIterativeDecodeEdges {n : ℕ} (S : Fin n → Fin (n + 2))
    [Fintype (ofPruferCode S).edgeSet] :
    (pruferIterativeDecodeEdges S).toFinset = (ofPruferCode S).edgeFinset := by
  ext e; rw [List.mem_toFinset, mem_edgeFinset, mem_pruferIterativeDecodeEdges_iff]
/-- Transported iterative Prüfer decoder on `AuxVertex d ρ` via `auxVertexEquiv hd hρ`. -/
def castDecodedEdgeList {d ρ : ℕ} (hd : 2 ≤ d) (hρ : 1 ≤ ρ) (S : Fin (ρ * d - 2) → AuxVertex d ρ) :
    List (Sym2 (AuxVertex d ρ)) :=
  (pruferIterativeDecodeEdges ((auxVertexEquiv hd hρ) ∘ S)).map
    (Sym2.map (auxVertexEquiv hd hρ).symm)
/-- For `2 ≤ d` and `1 ≤ ρ`, `castDecodedEdgeList hd hρ S` has exact length `ρ * d - 1`. -/
theorem length_castDecodedEdgeList {d ρ : ℕ} (hd : 2 ≤ d) (hρ : 1 ≤ ρ)
    (S : Fin (ρ * d - 2) → AuxVertex d ρ) : (castDecodedEdgeList hd hρ S).length = ρ * d - 1 := by
  have : 2 ≤ ρ * d := by nlinarith
  rw [castDecodedEdgeList, List.length_map, length_pruferIterativeDecodeEdges]; omega
/-- Contracted terminal-edge conductance `a_i a_j / (ρ (a_i + a_j))` on `Sym2 (Fin d)`. -/
noncomputable def castEdgeWeight {d : ℕ} (ρ : ℕ) (a : Fin d → ℝ) : Sym2 (Fin d) → ℝ :=
  Sym2.lift ⟨fun i j ↦ a i * a j / ((ρ : ℝ) * (a i + a j)),
    fun i j ↦ by dsimp only; rw [mul_comm (a i) (a j), add_comm (a i) (a j)]⟩
@[simp] theorem castEdgeWeight_mk {d : ℕ} (ρ : ℕ) (a : Fin d → ℝ) (i j : Fin d) :
    castEdgeWeight ρ a s(i, j) = a i * a j / ((ρ : ℝ) * (a i + a j)) := by rw [castEdgeWeight]; rfl
/-- Multiset of contracted cross-block terminal edges extracted from `T`. -/
noncomputable def castContractedEdges {d ρ : ℕ} (a : Fin d → ℝ)
    (T : SimpleGraph (AuxVertex d ρ)) : Multiset (Sym2 (Fin d) × ℝ) := by
  classical
  exact (T.edgeSet.toFinset.val.filter fun e ↦ ¬ (e.map auxTerminal).IsDiag).map
    fun e ↦ (e.map auxTerminal, castEdgeWeight ρ a (e.map auxTerminal))
/-- Single-pass contraction list of `CAST-SchurTree`: `[]` when `d ≤ 1`, else cross-block edges. -/
noncomputable def castContractEdgeList {d : ℕ} (ρ : ℕ) (a : Fin d → ℝ)
    (S : Fin (ρ * d - 2) → AuxVertex d ρ) : List (Sym2 (Fin d) × ℝ) :=
  if h : 2 ≤ d ∧ 1 ≤ ρ then (castDecodedEdgeList h.1 h.2 S).filterMap fun e ↦
    let et := e.map auxTerminal; if et.IsDiag then none else some (et, castEdgeWeight ρ a et)
  else []
@[simp] theorem castContractEdgeList_of_le_one {d : ℕ} (hd : d ≤ 1) (ρ : ℕ) (a : Fin d → ℝ)
    (S : Fin (ρ * d - 2) → AuxVertex d ρ) : castContractEdgeList ρ a S = [] :=
  dite_eq_right fun ⟨h2, _⟩ ↦ by omega
/-- Aggregating rank-one Laplacian terms of `castContractedEdges a T` gives `castUpdate a T`. -/
theorem sum_castContractedEdges_eq_castUpdate {d ρ : ℕ} (hρ : 1 ≤ ρ) (a : Fin d → ℝ)
    (T : SimpleGraph (AuxVertex d ρ)) :
    ((castContractedEdges a T).map (fun x ↦ x.2 • rankOnePairSym2 x.1)).sum = castUpdate a T := by
  classical
  rw [castContractedEdges, Multiset.map_map]
  change (∑ e ∈ T.edgeSet.toFinset.filter (fun e ↦ ¬ (e.map auxTerminal).IsDiag),
      castEdgeWeight ρ a (e.map auxTerminal) • rankOnePairSym2 (e.map auxTerminal)) = castUpdate a T
  have h1 : (∑ e ∈ T.edgeSet.toFinset.filter (fun e ↦ ¬ (e.map auxTerminal).IsDiag),
        castEdgeWeight ρ a (e.map auxTerminal) • rankOnePairSym2 (e.map auxTerminal)) =
      ∑ e ∈ T.edgeSet.toFinset, castAtomMatrix a e := by
    rw [Finset.sum_subset (Finset.filter_subset _ _)]
    · refine Finset.sum_congr rfl fun e _ ↦ ?_; induction e using Sym2.ind with | _ p q =>
        change castEdgeWeight ρ a s(_, _) • rankOnePairSym2 s(_, _) = castAtomMatrix a s(p, q)
        rw [castEdgeWeight_mk, rankOnePairSym2_mk, castAtomMatrix_mk]; congr 1
        rw [castAtomConductance_eq hρ a p q, auxTerminal_def, auxTerminal_def, div_eq_mul_inv,
          mul_inv, one_div, div_eq_mul_inv]; ring
    · intro e he hnot; induction e using Sym2.ind with | _ p q =>
        have hdiag : auxTerminal p = auxTerminal q := by_contra fun hne ↦
          hnot (Finset.mem_filter.mpr ⟨he, by change ¬ (s(_, _)).IsDiag; simpa using hne⟩)
        change castEdgeWeight ρ a s(_, _) • rankOnePairSym2 s(_, _) = 0
        rw [rankOnePairSym2_mk, hdiag, rankOnePair_self, smul_zero]
  have hsub : T.edgeSet.toFinset ⊆ (⊤ : SimpleGraph (AuxVertex d ρ)).edgeFinset := fun e he ↦
    mem_edgeFinset.mpr (edgeSet_mono le_top (Set.mem_toFinset.mp he))
  rw [h1, castUpdate_def, ← Finset.sum_subset hsub]
  · exact Finset.sum_congr rfl fun e he ↦ by simp [Set.mem_toFinset.mp he]
  · intro e _ hnot; simp [show e ∉ T.edgeSet from fun h ↦ hnot (Set.mem_toFinset.mpr h)]
/-- For `2 ≤ d` and `1 ≤ ρ`, `castContractEdgeList` sums to `castUpdate` (`length ≤ ρ * d - 1`). -/
theorem sum_and_length_castContractEdgeList {d ρ : ℕ} (hd : 2 ≤ d) (hρ : 1 ≤ ρ)
    (a : Fin d → ℝ) (S : Fin (ρ * d - 2) → AuxVertex d ρ) :
    ((castContractEdgeList ρ a S).map (fun x ↦ x.2 • rankOnePairSym2 x.1)).sum =
        castUpdate a (pruferDecodeEquiv (auxVertexEquiv hd hρ) S) ∧
      (castContractEdgeList ρ a S).length ≤ ρ * d - 1 := by
  refine ⟨?_, ?_⟩
  · classical
    let eqv := auxVertexEquiv hd hρ
    have hnodup : (castDecodedEdgeList hd hρ S).Nodup :=
      (nodup_pruferIterativeDecodeEdges _).map (Sym2.map.injective eqv.symm.injective)
    have hfin : (castDecodedEdgeList hd hρ S).toFinset =
        (pruferDecodeEquiv eqv S).edgeSet.toFinset := by
      ext e; rw [List.mem_toFinset, Set.mem_toFinset, castDecodedEdgeList, List.mem_map]
      induction e using Sym2.ind with | _ p q =>
        rw [pruferDecodeEquiv_def, mem_edgeSet]
        change (∃ b ∈ pruferIterativeDecodeEdges (eqv ∘ S), b.map eqv.symm = s(p, q)) ↔
          (ofPruferCode (eqv ∘ S)).Adj (eqv p) (eqv q)
        rw [← mem_edgeSet, ← mem_pruferIterativeDecodeEdges_iff]
        exact ⟨fun ⟨b, hb, heq⟩ ↦
          (by simpa [Sym2.map_map] using congrArg (Sym2.map eqv) heq : b = s(eqv p, eqv q)) ▸ hb,
          fun h ↦ ⟨s(eqv p, eqv q), h, by simp⟩⟩
    have hval : (↑(castDecodedEdgeList hd hρ S) : Multiset (Sym2 (AuxVertex d ρ))) =
        (pruferDecodeEquiv eqv S).edgeSet.toFinset.val := by
      rw [← hfin, List.toFinset_val, hnodup.dedup]
    have hfm : ∀ l : List (Sym2 (AuxVertex d ρ)),
        l.filterMap (fun e ↦ if (e.map auxTerminal).IsDiag then none
          else some (e.map auxTerminal, castEdgeWeight ρ a (e.map auxTerminal))) =
        (l.filter fun e ↦ ¬ (e.map auxTerminal).IsDiag).map
          (fun e ↦ (e.map auxTerminal, castEdgeWeight ρ a (e.map auxTerminal))) := fun l ↦ by
      induction l with | nil => rfl | cons x xs ih =>
        by_cases hx : (x.map auxTerminal).IsDiag <;> simp [List.filterMap, hx, ih]
    have hcoe : (↑(castContractEdgeList ρ a S) : Multiset (Sym2 (Fin d) × ℝ)) =
        castContractedEdges a (pruferDecodeEquiv eqv S) := by
      unfold castContractEdgeList; rw [dite_eq_left ⟨hd, hρ⟩, castContractedEdges, ← hval, hfm,
        ← Multiset.map_coe, ← Multiset.filter_coe]
    simpa using (congrArg (fun m : Multiset (Sym2 (Fin d) × ℝ) ↦
      (m.map (fun x ↦ x.2 • rankOnePairSym2 x.1)).sum) hcoe).trans
      (sum_castContractedEdges_eq_castUpdate hρ a (pruferDecodeEquiv eqv S))
  · unfold castContractEdgeList; rw [dite_eq_left ⟨hd, hρ⟩]
    exact (List.length_filterMap_le _ _).trans_eq (length_castDecodedEdgeList hd hρ S)
/-- Persistent structures allocated by `CAST-SchurTree` (alias table + code + tree edge list). -/
def castAllocatedSpace {d ρ : ℕ} (hd : 2 ≤ d) (hρ : 1 ≤ ρ)
    (S : Fin (ρ * d - 2) → AuxVertex d ρ) : ℕ :=
  Fintype.card (Fin d) + Fintype.card (Fin (ρ * d - 2)) + (castDecodedEdgeList hd hρ S).length
/-- Exactness, sparsity, and linear work/allocation guarantees of `CAST-SchurTree`: exact WUST
pushforward expectation, `≤ ρ * d - 1` contracted edges summing to `castUpdate`, and `≤ 4 * (ρ * d)`
total allocated structures (strictly `< d * (d - 1) / 2` when `6 * ρ + 1 < d`). -/
theorem castSchurTree_exact_and_cost {d ρ : ℕ} (hd : 2 ≤ d) (hρ : 1 ≤ ρ)
    {a : Fin d → ℝ} (ha : ∀ i : Fin d, 0 < a i)
    {E : Type*} [AddCommGroup E] [Module ℝ E] (F : Matrix (Fin d) (Fin d) ℝ → E) :
    ((∑ S : Fin (ρ * d - 2) → AuxVertex d ρ,
        (∏ t : Fin (ρ * d - 2), hierarchicalSymbolProb a (S t)) •
          F (((castContractEdgeList ρ a S).map (fun x ↦ x.2 • rankOnePairSym2 x.1)).sum)) =
      wustExpectation ⊤ (expandedCliqueWeight (ρ := ρ) a)
        (fun T ↦ F (castUpdate (ρ := ρ) a T))) ∧
    (∀ S : Fin (ρ * d - 2) → AuxVertex d ρ,
      ((castContractEdgeList ρ a S).map (fun x ↦ x.2 • rankOnePairSym2 x.1)).sum =
        castUpdate a (pruferDecodeEquiv (auxVertexEquiv hd hρ) S) ∧
      (castContractEdgeList ρ a S).length ≤ ρ * d - 1) ∧
    (∀ S : Fin (ρ * d - 2) → AuxVertex d ρ,
      Fintype.card (Fin d) + Fintype.card (Fin (ρ * d - 2)) +
          Fintype.card (Fin ((ρ * d - 2) + 2)) + (castDecodedEdgeList hd hρ S).length ≤
        4 * (ρ * d) ∧
      (6 * ρ + 1 < d → castAllocatedSpace hd hρ S < d * (d - 1) / 2 ∧
        castAllocatedSpace hd hρ S < (ρ * d) * (ρ * d - 1) / 2)) := by
  classical
  set eqv := auxVertexEquiv hd hρ
  refine ⟨?_, fun S ↦ sum_and_length_castContractEdgeList hd hρ a S, fun S ↦ ⟨?_, fun hd_gt ↦ ?_⟩⟩
  · simp_rw [prod_hierarchicalSymbolProb_eq_pruferSeqProb hρ ha,
      (sum_and_length_castContractEdgeList hd hρ a _).1]
    rw [← Finset.sum_fiberwise_of_maps_to (g := pruferDecodeEquiv eqv)
      (t := (⊤ : SimpleGraph (AuxVertex d ρ)).spanningTrees)
      (fun S _ ↦ mem_spanningTrees_iff.mpr ⟨le_top, isTree_pruferDecodeEquiv eqv S⟩),
      wustExpectation_def, Finset.smul_sum]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    rw [Finset.sum_congr rfl (fun S hS ↦ by rw [(Finset.mem_filter.mp hS).2]), ← Finset.sum_smul,
      Finset.sum_filter, ← pruferDecodedProb_def,
      weighted_prufer_sampling_expandedClique hρ eqv ha T, wustTreeProb_def, ite_eq_left hT,
      div_eq_inv_mul, mul_smul]
  · rw [Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, length_castDecodedEdgeList hd hρ S]
    have : d ≤ ρ * d := by simpa using Nat.mul_le_mul_right d hρ
    have : 2 ≤ ρ * d := by nlinarith
    omega
  · have hd_le : d ≤ ρ * d := by simpa using Nat.mul_le_mul_right d hρ
    have hsp : castAllocatedSpace hd hρ S ≤ 3 * (ρ * d) := by
      rw [castAllocatedSpace, Fintype.card_fin, Fintype.card_fin,
        length_castDecodedEdgeList hd hρ S]; omega
    have hmul : 2 * (3 * (ρ * d)) + 2 ≤ d * (d - 1) := by zify [show 1 ≤ d by omega]; nlinarith
    have h1 : 3 * (ρ * d) < d * (d - 1) / 2 := by omega
    have h2 : d * (d - 1) / 2 ≤ (ρ * d) * (ρ * d - 1) / 2 :=
      Nat.div_le_div_right (Nat.mul_le_mul hd_le (Nat.sub_le_sub_right hd_le 1))
    exact ⟨lt_of_le_of_lt hsp h1, lt_of_le_of_lt hsp (lt_of_lt_of_le h1 h2)⟩
end IterativePruferAndContraction

/-! ### 3. Sequential `CAST-Chol` Pivot Elimination -/

section CastCholElimination
/-- Lifts a local `d × d` matrix `H` onto `nbr : Fin d ↪ V` inside `Matrix V V ℝ`. -/
def liftNeighborhoodMatrix {V : Type*} [DecidableEq V] {d : ℕ} (nbr : Fin d ↪ V)
    (H : Matrix (Fin d) (Fin d) ℝ) : Matrix V V ℝ :=
  let P : Matrix V (Fin d) ℝ := Matrix.of fun x i ↦ if x = nbr i then 1 else 0; P * H * Pᵀ
private lemma liftNeighborhoodMatrix_rankOnePair {V : Type*} [DecidableEq V] {d : ℕ}
    (nbr : Fin d ↪ V) (i j : Fin d) :
    liftNeighborhoodMatrix nbr (rankOnePair i j) = rankOnePair (nbr i) (nbr j) := by
  let P : Matrix V (Fin d) ℝ := Matrix.of fun x k ↦ if x = nbr k then 1 else 0
  have hP : P *ᵥ unitDemand i j = unitDemand (nbr i) (nbr j) := by
    ext x; simp only [P, Matrix.mulVec, dotProduct, Matrix.of_apply, unitDemand_def, mul_sub,
      Finset.sum_sub_distrib]
    have hf : ∀ k : Fin d, (∑ a : Fin d,
        (if x = nbr a then (1 : ℝ) else 0) * @ite ℝ (a = k) (Classical.propDecidable _) 1 0) =
        @ite ℝ (x = nbr k) (Classical.propDecidable _) 1 0 := fun k ↦ by
      rw [Finset.sum_eq_single k (fun a _ ha ↦ by simp only [ha, ↓reduceIte, mul_zero])
        (fun hk ↦ absurd (Finset.mem_univ k) hk)]
      simp only [↓reduceIte, mul_one]; by_cases hx : x = nbr k <;> simp only [hx, ↓reduceIte]
    rw [hf i, hf j]
  ext x y; rw [liftNeighborhoodMatrix, rankOnePair_eq_vecMulVec_unitDemand,
    rankOnePair_eq_vecMulVec_unitDemand, ← hP]
  simp only [P, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Single pivot step of `CAST-Chol` on `L`: deletes `v`'s star and lifts contracted edges. -/
noncomputable def castPivotStepLaplacian {V : Type*} [DecidableEq V] {d : ℕ} (ρ : ℕ)
    (L : Matrix V V ℝ) (v : V) (nbr : Fin d ↪ V) (a : Fin d → ℝ)
    (S : Fin (ρ * d - 2) → AuxVertex d ρ) : Matrix V V ℝ :=
  L - (∑ i : Fin d, a i • rankOnePair v (nbr i)) + liftNeighborhoodMatrix nbr
    (((castContractEdgeList ρ a S).map (fun x ↦ x.2 • rankOnePairSym2 x.1)).sum)
/-- Edge-by-edge expansion of `castPivotStepLaplacian` over `castContractEdgeList ρ a S`. -/
theorem castPivotStepLaplacian_eq_delete_add_edges {V : Type*} [DecidableEq V] {d : ℕ} (ρ : ℕ)
    (L : Matrix V V ℝ) (v : V) (nbr : Fin d ↪ V) (a : Fin d → ℝ)
    (S : Fin (ρ * d - 2) → AuxVertex d ρ) :
    castPivotStepLaplacian ρ L v nbr a S = L - (∑ i : Fin d, a i • rankOnePair v (nbr i)) +
      ((castContractEdgeList ρ a S).map (fun x ↦ x.2 • rankOnePairSym2 (x.1.map nbr))).sum := by
  rw [castPivotStepLaplacian]; congr 1; induction (castContractEdgeList ρ a S) with
  | nil => simp [liftNeighborhoodMatrix]
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, liftNeighborhoodMatrix, Matrix.mul_add,
      Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul] at ih ⊢
    rw [ih]; congr 2; rcases x with ⟨f, h⟩; induction f using Sym2.ind with | _ i j =>
      change liftNeighborhoodMatrix nbr (rankOnePairSym2 s(i, j)) = rankOnePairSym2 s(nbr i, nbr j)
      rw [rankOnePairSym2_mk, rankOnePairSym2_mk, liftNeighborhoodMatrix_rankOnePair]
/-- Recorded pivot star `(v, d_v, nbr, a)` appended to the approximate Cholesky factor `F`. -/
structure PivotStar (V : Type*) where
  /-- Eliminated pivot vertex `v`. -/
  pivot : V
  /-- Residual active degree `d_v` of `pivot` at elimination time. -/
  deg : ℕ
  /-- Embedding of the `deg` active neighbors of `pivot` into `V`. -/
  nbr : Fin deg ↪ V
  /-- Incident residual conductances `a_1, ..., a_{d_v}` along `nbr`. -/
  conductance : Fin deg → ℝ
private def deletePivotNetwork {V : Type*} [DecidableEq V] (N : ResistorNetwork V) (v : V) :
    ResistorNetwork V where
  conductance x y := if x = v ∨ y = v then 0 else N.conductance x y
  conductance_nonneg x y := by by_cases h : x = v ∨ y = v <;> simp [h, N.conductance_nonneg x y]
  conductance_symm x y := if_congr (by rw [or_comm]) rfl (N.conductance_symm x y)
  conductance_self x := by simp [N.conductance_self]
private def singleEdgeNetwork {V : Type*} [DecidableEq V] (eu : Sym2 V) (h : ℝ) :
    ResistorNetwork V where
  conductance x y := if ¬ eu.IsDiag ∧ s(x, y) = eu then max 0 h else 0
  conductance_nonneg _ _ := by split_ifs <;> simp
  conductance_symm _ _ := if_congr (by rw [Sym2.eq_swap]) rfl rfl
  conductance_self x := ite_eq_right fun ⟨hnd, heq⟩ ↦ hnd (heq ▸ Sym2.mk_isDiag_iff.mpr rfl)
private lemma laplacianMatrix_singleEdgeNetwork {V : Type*} [Fintype V] [DecidableEq V]
    {eu : Sym2 V} (hnd : ¬ eu.IsDiag) {h : ℝ} (hh : 0 ≤ h) :
    (singleEdgeNetwork eu h).laplacianMatrix = h • rankOnePairSym2 eu := by
  rw [ResistorNetwork.laplacianMatrix_eq_sum_sym2, Finset.sum_eq_single eu]
  · induction eu using Sym2.ind with | _ u w =>
      rw [ResistorNetwork.conductanceSym2_mk]; simp [singleEdgeNetwork, hnd, max_eq_right hh]
  · intro e _ he; induction e using Sym2.ind with | _ x y =>
      rw [ResistorNetwork.conductanceSym2_mk]; simp [singleEdgeNetwork, he]
  · exact fun hmem ↦ absurd (Finset.mem_univ eu) hmem
/-- Network-level pivot step of `CAST-Chol`: zeroes `v`'s incident edges and adds fill-in edges. -/
noncomputable def castPivotStepNetwork {V : Type*} [DecidableEq V] {d : ℕ} (ρ : ℕ)
    (N : ResistorNetwork V) (v : V) (nbr : Fin d ↪ V) (a : Fin d → ℝ)
    (S : Fin (ρ * d - 2) → AuxVertex d ρ) : ResistorNetwork V :=
  (castContractEdgeList ρ a S).foldl
    (fun M item ↦ M.add (singleEdgeNetwork (item.1.map nbr) item.2)) (deletePivotNetwork N v)
/-- When `nbr` enumerates all active neighbors of `v` with `a i = N.conductance v (nbr i)`, the
Laplacian of `castPivotStepNetwork` equals `castPivotStepLaplacian`. -/
theorem laplacianMatrix_castPivotStepNetwork {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (ρ : ℕ) (N : ResistorNetwork V) (v : V) (nbr : Fin d ↪ V)
    (hnbr_supp : ∀ w : V, w ≠ v → w ∉ Set.range nbr → N.conductance v w = 0)
    {a : Fin d → ℝ} (ha_eq : ∀ i : Fin d, a i = N.conductance v (nbr i))
    (S : Fin (ρ * d - 2) → AuxVertex d ρ) :
    (castPivotStepNetwork ρ N v nbr a S).laplacianMatrix =
      castPivotStepLaplacian ρ N.laplacianMatrix v nbr a S := by
  have ha_nn : ∀ i : Fin d, 0 ≤ a i := fun i ↦ ha_eq i ▸ N.conductance_nonneg v (nbr i)
  have hdel : (deletePivotNetwork N v).laplacianMatrix =
      N.laplacianMatrix - ∑ i : Fin d, N.conductance v (nbr i) • rankOnePair v (nbr i) := by
    ext r s; rw [ResistorNetwork.laplacianMatrix_eq_sum_rankOnePair, Matrix.sub_apply,
      ResistorNetwork.laplacianMatrix_eq_sum_rankOnePair]
    simp only [deletePivotNetwork, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    have hsum_nbr : ∑ y : V, N.conductance v y * rankOnePair v y r s =
        ∑ i : Fin d, N.conductance v (nbr i) * rankOnePair v (nbr i) r s := by
      rw [← Finset.sum_map Finset.univ nbr (fun y ↦ N.conductance v y * rankOnePair v y r s)]
      refine (Finset.sum_subset (Finset.subset_univ _) fun y _ hy ↦ ?_).symm; by_cases hyv : y = v
      · subst hyv; simp [N.conductance_self]
      · rw [hnbr_supp y hyv fun ⟨i, hi⟩ ↦ hy (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, hi⟩),
          zero_mul]
    have hdiff : (∑ x : V, ∑ y : V, N.conductance x y * rankOnePair x y r s) -
        (∑ x : V, ∑ y : V, (if x = v ∨ y = v then 0 else N.conductance x y) * rankOnePair x y r s) =
        2 * ∑ i : Fin d, N.conductance v (nbr i) * rankOnePair v (nbr i) r s := by
      rw [← Finset.sum_sub_distrib]; simp_rw [← Finset.sum_sub_distrib]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v)]
      have hrow : ∀ x ∈ Finset.univ.erase v,
          (∑ y : V, (N.conductance x y * rankOnePair x y r s -
            (if x = v ∨ y = v then 0 else N.conductance x y) * rankOnePair x y r s)) =
          N.conductance v x * rankOnePair v x r s := fun x hx ↦ by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v)]
        simp only [or_true, ↓reduceIte, zero_mul, sub_zero]
        rw [Finset.sum_eq_zero fun y hy ↦ by simp [Finset.ne_of_mem_erase hx,
          Finset.ne_of_mem_erase hy], add_zero, N.conductance_symm x v, rankOnePair_symm x v]
      have h0 := Finset.add_sum_erase Finset.univ
        (fun x ↦ N.conductance v x * rankOnePair v x r s) (Finset.mem_univ v)
      rw [N.conductance_self v, zero_mul, zero_add] at h0
      simp only [true_or, ↓reduceIte, zero_mul, sub_zero]
      rw [Finset.sum_congr rfl hrow, h0.trans hsum_nbr, hsum_nbr]; ring
    linarith
  have hmem_prop : ∀ {item : Sym2 (Fin d) × ℝ}, item ∈ castContractEdgeList ρ a S →
      ¬ (item.1.map nbr).IsDiag ∧ 0 ≤ item.2 := fun {item} hmem ↦ by
    unfold castContractEdgeList at hmem; split_ifs at hmem with h
    · obtain ⟨e, _, hfm⟩ := List.mem_filterMap.mp hmem; by_cases hd : (e.map auxTerminal).IsDiag
      · simp [hd] at hfm
      · rw [ite_eq_right hd, Option.some.injEq] at hfm; rcases hfm with rfl
        generalize e.map auxTerminal = et at hd ⊢; induction et using Sym2.ind with | _ i j =>
          exact ⟨by simpa using fun hij : nbr i = nbr j ↦
            (by simpa using hd : i ≠ j) (nbr.injective hij), by
            rw [castEdgeWeight_mk]; exact div_nonneg (mul_nonneg (ha_nn i) (ha_nn j))
              (mul_nonneg (Nat.cast_nonneg ρ) (add_nonneg (ha_nn i) (ha_nn j)))⟩
    · simp at hmem
  have hfold : ∀ (l : List (Sym2 (Fin d) × ℝ)), (∀ x ∈ l, ¬ (x.1.map nbr).IsDiag ∧ 0 ≤ x.2) →
      ∀ (M : ResistorNetwork V),
        (l.foldl (fun M' x ↦ M'.add (singleEdgeNetwork (x.1.map nbr) x.2)) M).laplacianMatrix =
          M.laplacianMatrix + (l.map (fun x ↦ x.2 • rankOnePairSym2 (x.1.map nbr))).sum := by
    intro l; induction l with | nil => intro _ M; simp | cons x xs ih =>
      intro hall M; obtain ⟨hnd, hh⟩ := hall x List.mem_cons_self
      rw [List.foldl_cons, ih fun y hy ↦ hall y (List.mem_cons_of_mem _ hy),
        ResistorNetwork.laplacianMatrix_add, laplacianMatrix_singleEdgeNetwork hnd hh,
        List.map_cons, List.sum_cons, add_assoc]
  rw [castPivotStepNetwork, hfold _ fun _ hm ↦ hmem_prop hm, hdel,
    castPivotStepLaplacian_eq_delete_add_edges]; congr 2
  exact Finset.sum_congr rfl fun i _ ↦ by rw [ha_eq i]
/-- Eliminating pivot `v` from `N.laplacianMatrix` via `castPivotStepLaplacian` zeroes out row and
column `v` whenever `nbr` enumerates all active neighbors of `v` in `N`. -/
theorem castPivotStepLaplacian_eliminates_pivot {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (ρ : ℕ) (N : ResistorNetwork V) (v : V) (nbr : Fin d ↪ V) (hnbr_ne : ∀ i : Fin d, nbr i ≠ v)
    (hnbr_supp : ∀ w : V, w ≠ v → w ∉ Set.range nbr → N.conductance v w = 0)
    (S : Fin (ρ * d - 2) → AuxVertex d ρ) (w : V) :
    let a : Fin d → ℝ := fun i ↦ N.conductance v (nbr i)
    castPivotStepLaplacian ρ N.laplacianMatrix v nbr a S v w = 0 ∧
      castPivotStepLaplacian ρ N.laplacianMatrix v nbr a S w v = 0 := by
  intro a; let M := castPivotStepNetwork ρ N v nbr a S
  have hM0 : ∀ z : V, M.conductance v z = 0 := fun z ↦ by
    have hfold : ∀ (l : List (Sym2 (Fin d) × ℝ)) (K : ResistorNetwork V), K.conductance v z = 0 →
        (l.foldl (fun M' x ↦ M'.add (singleEdgeNetwork (x.1.map nbr) x.2)) K).conductance v z =
          0 := by
      intro l; induction l with | nil => exact fun _ hK ↦ hK | cons x xs ih =>
        intro K hK; refine ih _ ?_; change K.conductance v z +
          (if ¬ (x.1.map nbr).IsDiag ∧ s(v, z) = x.1.map nbr then _ else 0) = 0
        rw [hK, ite_eq_right (fun ⟨_, heq⟩ ↦ by
          obtain ⟨i, _, hi⟩ := Sym2.mem_map.mp (heq ▸ Sym2.mem_mk_left v z)
          exact hnbr_ne i hi), add_zero]
    exact hfold _ _ (by simp [deletePivotNetwork])
  change _ = 0 ∧ _ = 0
  rw [← laplacianMatrix_castPivotStepNetwork ρ N v nbr hnbr_supp (a := a) (fun _ ↦ rfl) S]
  change M.laplacianMatrix v w = 0 ∧ M.laplacianMatrix w v = 0
  rw [ResistorNetwork.laplacianMatrix_apply, ResistorNetwork.laplacianMatrix_apply]
  by_cases hvw : v = w
  · subst hvw; simp [hM0]
  · simp [ite_eq_right hvw, ite_eq_right (Ne.symm hvw), M.conductance_symm w v, hM0 w]
/-- Extracts the canonical `PivotStar V` of `v` in `N` over `{u | 0 < N.conductance v u}`. -/
noncomputable def extractPivotStar {V : Type*} [Fintype V] (N : ResistorNetwork V) (v : V) :
    PivotStar V := by
  classical
  let U : Finset V := Finset.univ.filter (fun u ↦ 0 < N.conductance v u)
  let emb : Fin U.card ↪ V :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe U)).symm.toEmbedding.trans (Embedding.subtype _)
  exact { pivot := v, deg := U.card, nbr := emb, conductance := fun i ↦ N.conductance v (emb i) }
private noncomputable def castCholStep {V : Type*} [Fintype V] [DecidableEq V] (ρ : ℕ)
    (codes : (v : V) → (d : ℕ) → Fin (ρ * d - 2) → AuxVertex d ρ)
    (state : ResistorNetwork V × List (PivotStar V)) (v : V) :
    ResistorNetwork V × List (PivotStar V) :=
  let star := extractPivotStar state.1 v
  (castPivotStepNetwork ρ state.1 v star.nbr star.conductance (codes v star.deg), state.2 ++ [star])
/-- Sequential multi-pivot `CAST-Chol` elimination over `pivots : List V`. -/
noncomputable def castCholEliminate {V : Type*} [Fintype V] [DecidableEq V] (ρ : ℕ)
    (N₀ : ResistorNetwork V) (pivots : List V)
    (codes : (v : V) → (d : ℕ) → Fin (ρ * d - 2) → AuxVertex d ρ) :
    ResistorNetwork V × List (PivotStar V) :=
  pivots.foldl (castCholStep ρ codes) (N₀, [])
/-- Per-pivot operation count `d + (ρ * d - 2) + ρ * d + (ρ * d - 1)` of `CAST-SchurTree`. -/
def castPivotWork (d ρ : ℕ) : ℕ := d + (ρ * d - 2) + ρ * d + (ρ * d - 1)
private lemma castPivotWork_le {ρ : ℕ} (hρ : 1 ≤ ρ) (d : ℕ) : castPivotWork d ρ ≤ 4 * ρ * d := by
  rw [castPivotWork]; have : d ≤ ρ * d := by simpa using Nat.mul_le_mul_right d hρ
  have : 4 * (ρ * d) = 4 * ρ * d := (Nat.mul_assoc 4 ρ d).symm; omega
/-- Total elimination work bound across `V`: `∑ v : V, castPivotWork (d v) ρ ≤ 4 * ρ * ∑ v, d v`. -/
theorem sum_castPivotWork_le {V : Type*} [Fintype V] {ρ : ℕ} (hρ : 1 ≤ ρ) (d : V → ℕ) :
    ∑ v : V, castPivotWork (d v) ρ ≤ 4 * ρ * ∑ v : V, d v := by
  rw [Finset.mul_sum]; exact Finset.sum_le_sum fun v _ ↦ castPivotWork_le hρ (d v)
/-- Summed per-pivot work across `castCholEliminate` is `≤ 4 * ρ` times summed residual degrees. -/
theorem sum_castCholEliminate_work_le {V : Type*} [Fintype V] [DecidableEq V] {ρ : ℕ} (hρ : 1 ≤ ρ)
    (N₀ : ResistorNetwork V) (pivots : List V)
    (codes : (v : V) → (d : ℕ) → Fin (ρ * d - 2) → AuxVertex d ρ) :
    (((castCholEliminate ρ N₀ pivots codes).2).map (fun s ↦ castPivotWork s.deg ρ)).sum ≤
      4 * ρ * (((castCholEliminate ρ N₀ pivots codes).2).map PivotStar.deg).sum := by
  suffices ∀ l : List (PivotStar V),
      (l.map (fun s ↦ castPivotWork s.deg ρ)).sum ≤ 4 * ρ * (l.map PivotStar.deg).sum from this _
  intro l; induction l with | nil => simp | cons s xs ih =>
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]; have := castPivotWork_le hρ s.deg; omega
end CastCholElimination

end Papers.arxiv_2609_09255
end
