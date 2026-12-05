module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris J Mitchell, Peter R Wild,
   "Weight-constrained universal sequences", arXiv:2607.22350 (v4),
   https://arxiv.org/abs/2607.22350v4. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_22350.PseudoweightSingleLevel
import Papers.arxiv_2607_22350.DigitSumSubgraph

/-!
# Interval-Pseudoweight Eulerian Characterization and Cut-Down de Bruijn Sequences

This module completes Section 5 of Chris J Mitchell and Peter R Wild, *Weight-constrained
universal sequences* (arXiv:2607.22350v4), characterizing when $P_k^{r,s}(n-1)$ is Eulerian for
distinct integer bounds $r < s$ and deriving cut-down de Bruijn sequences:

- `zerosToHalfK` and `lemma_change_zeros_to_half_k` (Lemma 5.5): replacing zeros by $k / 2$ for
  even $k$.
- `theorem_P_characteristic_k_even` (Theorem 5.6):
  characterization of $P_k^{r,r+1}(n-1)$ for even $k \ge 4$ via reduction to
  $S_{k-1}^{r-n,r-n+1}(n-1)$.
- `lemma_k_odd_zero_free_path` (Lemma 5.7): existence of
  zero-free paths in $P_k^{r,r+1/2}(n-1)$ for odd $k$.
- `theorem_P_characteristic_k_odd` (Theorem 5.8):
  characterization of $P_k^{r,r+1}(n-1)$ for odd $k \ge 3$.
- `corollary_P_characteristic` (Corollary 5.9):
  characterization of $P_k^{r,s}(n-1)$ for arbitrary integers $r < s$.
- `lemma_old_P_lemma` (Result 5.1), `witness_lemma_old_P_lemma`,
  `exists_pseudoWeight_cutDownDeBruijnSeq`, and `witness_pseudoWeight_cutDownDeBruijnSeq`.

## Source correspondence

Corresponds to Result 5.1, Lemma 5.5, Theorem 5.6,
Lemma 5.7, Theorem 5.8, and Corollary 5.9 of `arXiv:2607.22350v4`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2607_22350

open Finset Function Relation

private lemma pseudoWeightSubgraph_mono {k n : ℕ} (hn : 2 ≤ n) {r₁ r₂ s₁ s₂ : ℚ}
    (hr : r₂ ≤ r₁) (hs : s₁ ≤ s₂) :
    pseudoWeightSubgraph (k := k) hn r₁ s₁ ≤ pseudoWeightSubgraph (k := k) hn r₂ s₂ := by
  refine ⟨fun v hv ↦ ?_, fun u v huv ↦ ?_⟩
  · obtain ⟨x, h | h⟩ := hv
    · exact ⟨x, .inl ⟨h.1, hr.trans h.2.1, h.2.2.trans hs⟩⟩
    · exact ⟨x, .inr ⟨h.1, hr.trans h.2.1, h.2.2.trans hs⟩⟩
  · rw [pseudoWeightSubgraph_adj] at huv ⊢
    exact ⟨huv.1, hr.trans huv.2.1, huv.2.2.trans hs⟩

section Lemma5_5_And_Theorem5_6

/-- Replace every `0` entry of a $k$-ary $n$-tuple with `k / 2`. -/
@[expose] def zerosToHalfK {k n : ℕ} (a : KTuple k n) : KTuple k n :=
  tupleOfFn fun i : Fin n ↦ if coord a i = 0 then ((k / 2 : ℕ) : ZMod k) else coord a i

@[simp]
lemma coord_zerosToHalfK {k n : ℕ} (a : KTuple k n) (i : Fin n) :
    coord (zerosToHalfK a) i = if coord a i = 0 then ((k / 2 : ℕ) : ZMod k) else coord a i := by
  simp [zerosToHalfK]

lemma zerosToHalfK_zero_free {k n : ℕ} (hk : 4 ≤ k) (a : KTuple k n) (i : Fin n) :
    coord (zerosToHalfK a) i ≠ 0 := by
  have : NeZero k := ⟨by omega⟩
  rw [coord_zerosToHalfK]
  split_ifs with h0
  · intro hhalf
    have := congrArg ZMod.val hhalf
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at this
    omega
  · exact h0

lemma pseudoWeight_zerosToHalfK {k n : ℕ} (hk : 4 ≤ k) (heven : Even k) (a : KTuple k n) :
    pseudoWeight (zerosToHalfK a) = pseudoWeight a := by
  have : NeZero k := ⟨by omega⟩
  have hhalf_nz : ((k / 2 : ℕ) : ZMod k) ≠ 0 := by
    intro h0; have := congrArg ZMod.val h0
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at this; omega
  have h2 : twoPseudoWeight (zerosToHalfK a) = twoPseudoWeight a := by
    rw [twoPseudoWeight_def, twoPseudoWeight_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [coord_zerosToHalfK]
    split_ifs with h0
    · rw [h0, twoPseudoSymbolWeight_natCast (by omega) (k / 2) (by omega) (by omega)]
      simp only [twoPseudoSymbolWeight_def, ↓reduceIte]
      rcases heven with ⟨c, rfl⟩; omega
    · rfl
  have h1 := two_mul_pseudoWeight (zerosToHalfK a)
  have h2' := two_mul_pseudoWeight a
  rw [h2] at h1
  linarith

/-- Lemma 5.5: if $n \ge 2$, $k > 2$ is even,
$n \le r \le n(k - 1)$, $\mathbf{a}$ is an edge in $P_k^{r,r}(n-1)$, and $\bar{\mathbf{a}}$
equals $\mathbf{a}$ with every $0$ changed to $k / 2$, then there exist directed paths in
$P_k^{r,r}(n-1)$ from $\mathbf{a}$ to $\bar{\mathbf{a}}$ and from $\bar{\mathbf{a}}$ to
$\mathbf{a}$. -/
theorem lemma_change_zeros_to_half_k {k n : ℕ} [NeZero k] (hk : 3 ≤ k) (heven : Even k)
    (hn : 2 ≤ n) (r : ℚ) (a : KTuple k n) (ha : pseudoWeight a = r) :
    EdgeReachable (pseudoWeightSubgraph (k := k) hn r r) hn a (zerosToHalfK a) ∧
      EdgeReachable (pseudoWeightSubgraph (k := k) hn r r) hn (zerosToHalfK a) a := by
  have hk4 : 4 ≤ k := by rcases heven with ⟨c, rfl⟩; omega
  let P := pseudoWeightSubgraph (k := k) hn r r
  let pref (m : ℕ) : KTuple k n :=
    tupleOfFn fun i : Fin n ↦
      if i.1 < m then (if coord a i = 0 then ((k / 2 : ℕ) : ZMod k) else coord a i)
      else coord a i
  have hhalf_w : twoPseudoSymbolWeight k ((k / 2 : ℕ) : ZMod k) = k := by
    rw [twoPseudoSymbolWeight_natCast (by omega) (k / 2) (by omega) (by omega)]
    rcases heven with ⟨c, rfl⟩; omega
  have hw_pref : ∀ m : ℕ, pseudoWeight (pref m) = r := by
    intro m
    have h2 : twoPseudoWeight (pref m) = twoPseudoWeight a := by
      rw [twoPseudoWeight_def, twoPseudoWeight_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [pref]; rw [coord_tupleOfFn]
      split_ifs with him ha0
      · rw [ha0, hhalf_w]; simp [twoPseudoSymbolWeight_def]
      · rfl
      · rfl
    have h1 := two_mul_pseudoWeight (pref m)
    have h2' := two_mul_pseudoWeight a
    rw [h2] at h1
    linarith
  have hstep : ∀ m : ℕ, m ≤ n →
      EdgeReachable P hn a (pref m) ∧ EdgeReachable P hn (pref m) a := by
    intro m hm
    induction m with
    | zero =>
      have hp0 : pref 0 = a := by ext i; simp [pref]
      rw [hp0]
      exact ⟨.refl P hn a, .refl P hn a⟩
    | succ m ih =>
      obtain ⟨h_to, h_from⟩ := ih (by omega)
      let pos : Fin n := ⟨m, by omega⟩
      have hdiff : ∀ i : Fin n, i ≠ pos → coord (pref m) i = coord (pref (m + 1)) i := by
        intro i hip
        have hne : i.1 ≠ m := fun h ↦ hip (Fin.ext h)
        dsimp [pref]; simp only [coord_tupleOfFn]
        have hiff : i.1 < m ↔ i.1 < m + 1 := by omega
        simp only [hiff]
      obtain ⟨h1, h2⟩ := lemma_one_change hn pseudoWeight (isPermutationAgnostic_pseudoWeight k n)
        (le_refl r) (hw_pref m) (hw_pref (m + 1)) pos hdiff
      have hmid_adj : P.Adj (tupleSrc hn (pref m)) (tupleDst hn (pref m)) :=
        (pseudoWeightSubgraph_adj_tupleSrc_tupleDst_iff hn r r (pref m)).mpr
          ⟨le_of_eq (hw_pref m).symm, le_of_eq (hw_pref m)⟩
      exact ⟨h_to.trans hmid_adj h1, h2.trans hmid_adj h_from⟩
  have hpn : pref n = zerosToHalfK a := by
    ext i; simp [pref, zerosToHalfK]
  rw [← hpn]
  exact hstep n le_rfl

/-- Lift symbols of $\mathbb{Z}_{k-1}$ into $\{1, \dots, k - 1\} \subset \mathbb{Z}_k$ via
$x \mapsto x + 1$. -/
private def liftSym (k : ℕ) (x : ZMod (k - 1)) : ZMod k :=
  ((x.val + 1 : ℕ) : ZMod k)

/-- Project nonzero symbols of $\mathbb{Z}_k$ into $\mathbb{Z}_{k-1}$ via $y \mapsto y - 1$. -/
private def dropSym (k : ℕ) (y : ZMod k) : ZMod (k - 1) :=
  ((y.val - 1 : ℕ) : ZMod (k - 1))

private lemma liftSym_ne_zero {k : ℕ} (hk : 3 ≤ k) (x : ZMod (k - 1)) :
    liftSym k x ≠ 0 := by
  have : NeZero k := ⟨by omega⟩
  have : NeZero (k - 1) := ⟨by omega⟩
  have hlt := ZMod.val_lt x
  intro h0
  have := congrArg ZMod.val h0
  rw [liftSym, ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at this
  omega

private lemma liftSym_dropSym {k : ℕ} (hk : 3 ≤ k) {y : ZMod k} (hy : y ≠ 0) :
    liftSym k (dropSym k y) = y := by
  have : NeZero k := ⟨by omega⟩
  have : NeZero (k - 1) := ⟨by omega⟩
  have hy_pos : 0 < y.val := Nat.pos_of_ne_zero fun hv ↦ hy ((ZMod.val_eq_zero _).mp hv)
  have hy_lt := ZMod.val_lt y
  apply ZMod.val_injective k
  have hsub : (((y.val - 1 : ℕ) : ZMod (k - 1))).val = y.val - 1 :=
    ZMod.val_natCast_of_lt (by omega)
  rw [liftSym, dropSym, hsub, ZMod.val_natCast_of_lt (by omega)]
  omega

private lemma pseudoWeight_mapTuple_liftSym {k n : ℕ} (hk : 3 ≤ k) (b : KTuple (k - 1) n) :
    pseudoWeight (mapTuple (liftSym k) b) = (digitSum b : ℚ) + (n : ℚ) := by
  have : NeZero k := ⟨by omega⟩
  have : NeZero (k - 1) := ⟨by omega⟩
  have h2 : twoPseudoWeight (mapTuple (liftSym k) b) = 2 * (digitSum b + n) := by
    rw [twoPseudoWeight_def, digitSum]
    calc ∑ i : Fin n, twoPseudoSymbolWeight k (coord (mapTuple (liftSym k) b) i)
        = ∑ i : Fin n, 2 * ((coord b i).val + 1) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [coord_mapTuple]
          have hlt := ZMod.val_lt (coord b i)
          rw [liftSym, twoPseudoSymbolWeight_natCast (by omega) _ (by omega) (by omega)]
      _ = 2 * (∑ i : Fin n, (coord b i).val + n) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, smul_eq_mul, mul_one]
  have hq := two_mul_pseudoWeight (mapTuple (liftSym k) b)
  rw [h2] at hq
  push_cast at hq
  linarith

private lemma reflTransGen_map_of_coe {V₁ V₂ : Type*} {G₁ : Digraph V₁} {G₂ : Digraph V₂}
    {S₁ : G₁.Subgraph} {S₂ : G₂.Subgraph} (f : V₁ → V₂)
    (hf : ∀ {u v : V₁}, S₁.Adj u v → S₂.Adj (f u) (f v))
    {u v : V₁} (hu : u ∈ S₁.verts) (hv : v ∈ S₁.verts)
    (hrt : Relation.ReflTransGen S₁.coe.Adj ⟨u, hu⟩ ⟨v, hv⟩) :
    Relation.ReflTransGen S₂.Adj (f u) (f v) := by
  generalize hx : (⟨u, hu⟩ : S₁.verts) = x at hrt
  generalize hy : (⟨v, hv⟩ : S₁.verts) = y at hrt
  induction hrt generalizing v with
  | refl =>
    have huv := congrArg Subtype.val (hx.trans hy.symm)
    dsimp at huv; rw [huv]
  | @tail w z _ hwz ih =>
    have hvz := congrArg Subtype.val hy
    dsimp at hvz; subst hvz
    exact (ih w.2 rfl).tail (hf hwz)

/-- Theorem 5.6: if $n \ge 2$ and $k > 2$ is even,
then $P_k^{r, r+1}(n-1)$ is Eulerian for every integer $r$ satisfying $n \le r < (k - 1)n$. -/
theorem theorem_P_characteristic_k_even {k n r : ℕ} [NeZero k] (hk : 3 ≤ k) (heven : Even k)
    (hn : 2 ≤ n) (hr_lo : n ≤ r) (hr_hi : r < (k - 1) * n) :
    IsEulerianSubgraph (pseudoWeightSubgraph (k := k) hn r ((r : ℚ) + 1)) := by
  have hk4 : 4 ≤ k := by rcases heven with ⟨c, rfl⟩; omega
  rw [isEulerianSubgraph_iff]
  classical
  have : NeZero (k - 1) := ⟨by omega⟩
  let P := pseudoWeightSubgraph (k := k) hn r ((r : ℚ) + 1)
  let S := digitSumSubgraph (k := k - 1) hn (r - n) (r - n + 1)
  have hsub_ub : r - n < n * ((k - 1) - 1) := by
    have hexp : (k - 1) * n = ((k - 1) - 1) * n + n := by
      calc (k - 1) * n = (((k - 1) - 1) + 1) * n := by congr 1; omega
        _ = ((k - 1) - 1) * n + n := by ring
    have hcomm : ((k - 1) - 1) * n = n * ((k - 1) - 1) := Nat.mul_comm _ _
    omega
  have hS_eul : IsEulerianSubgraph S :=
    theorem_S_characteristic_ii (k := k - 1) (by omega) hn hsub_ub
  obtain ⟨hv_ne, _, hS_sc⟩ := hS_eul
  have hmap_S_to_P :
      ∀ {u v : KTuple (k - 1) (n - 1)}, S.Adj u v →
        P.Adj (mapTuple (liftSym k) u) (mapTuple (liftSym k) v) := by
    intro u v huv
    rw [digitSumSubgraph_adj] at huv
    rw [pseudoWeightSubgraph_adj, edgeTuple_mapTuple hn (liftSym k) u v,
      pseudoWeight_mapTuple_liftSym hk]
    refine ⟨deBruijnAdj_mapTuple (by omega) (liftSym k) huv.1, ?_, ?_⟩
    · have h1 : ((r - n : ℕ) : ℚ) ≤ (digitSum (edgeTuple hn u v) : ℚ) := by
        exact_mod_cast huv.2.1
      rw [Nat.cast_sub hr_lo] at h1
      linarith
    · have h2 : (digitSum (edgeTuple hn u v) : ℚ) ≤ (((r - n + 1 : ℕ) : ℚ)) := by
        exact_mod_cast huv.2.2
      rw [Nat.cast_add, Nat.cast_sub hr_lo, Nat.cast_one] at h2
      linarith
  have hne : Nonempty P.verts := by
    obtain ⟨v₀, hv₀⟩ := hv_ne
    obtain ⟨w, hvw | hvw⟩ := hv₀
    · exact ⟨⟨mapTuple (liftSym k) v₀, P.head_vert (hmap_S_to_P hvw)⟩⟩
    · exact ⟨⟨mapTuple (liftSym k) v₀, P.tail_vert (hmap_S_to_P hvw)⟩⟩
  refine ⟨hne, lemma_P_balanced (k := k) hn _ _, ?_⟩
  apply isStronglyConnected_weightSubgraph_of_edgeReachable hn pseudoWeight
    (pseudoWeightQ_cyclicShift (by omega)) _ _
  intro a b ha_lo ha_hi hb_lo hb_hi
  have hx_cases_fn : ∀ x : KTuple k n, (r : ℚ) ≤ pseudoWeight x → pseudoWeight x ≤ (r : ℚ) + 1 →
      pseudoWeight x = (r : ℚ) ∨ pseudoWeight x = (r : ℚ) + 1 := by
    intro x hx_lo hx_hi
    have h2x := two_mul_pseudoWeight x
    have hle1 : 2 * r ≤ twoPseudoWeight x := by
      exact_mod_cast (show ((2 * r : ℕ) : ℚ) ≤ (twoPseudoWeight x : ℚ) by push_cast; linarith)
    have hle2 : twoPseudoWeight x ≤ 2 * (r + 1) := by
      exact_mod_cast (show (twoPseudoWeight x : ℚ) ≤ ((2 * (r + 1) : ℕ) : ℚ) by
        push_cast; linarith)
    have hev_x : Even (twoPseudoWeight x) := by
      rw [twoPseudoWeight_def]
      refine Finset.even_sum _ fun i _ ↦ ?_
      rw [twoPseudoSymbolWeight_def]
      split_ifs
      · exact heven
      · exact even_two_mul _
    rcases hev_x with ⟨m, hm⟩
    rw [← two_mul] at hm
    have hm_cases : m = r ∨ m = r + 1 := by omega
    rcases hm_cases with hmr | hmr
    · left
      have hcast : ((twoPseudoWeight x : ℕ) : ℚ) = 2 * (r : ℚ) := by
        rw [hm, hmr]; push_cast; ring
      linarith
    · right
      have hcast : ((twoPseudoWeight x : ℕ) : ℚ) = 2 * ((r : ℚ) + 1) := by
        rw [hm, hmr]; push_cast; ring
      linarith
  have h_to_zf : ∀ x : KTuple k n, (r : ℚ) ≤ pseudoWeight x → pseudoWeight x ≤ (r : ℚ) + 1 →
      EdgeReachable P hn x (zerosToHalfK x) ∧ EdgeReachable P hn (zerosToHalfK x) x := by
    intro x hx_lo hx_hi
    rcases hx_cases_fn x hx_lo hx_hi with hxr | hxr1
    · obtain ⟨p1, p2⟩ := lemma_change_zeros_to_half_k hk heven hn (r : ℚ) x hxr
      have hmono : pseudoWeightSubgraph (k := k) hn r r ≤ P :=
        pseudoWeightSubgraph_mono hn le_rfl (by linarith)
      exact ⟨EdgeReachable.mono hmono p1, EdgeReachable.mono hmono p2⟩
    · obtain ⟨p1, p2⟩ := lemma_change_zeros_to_half_k hk heven hn ((r : ℚ) + 1) x hxr1
      have hmono : pseudoWeightSubgraph (k := k) hn ((r : ℚ) + 1) ((r : ℚ) + 1) ≤ P :=
        pseudoWeightSubgraph_mono hn (by linarith) le_rfl
      exact ⟨EdgeReachable.mono hmono p1, EdgeReachable.mono hmono p2⟩
  obtain ⟨ha_zf, _⟩ := h_to_zf a ha_lo ha_hi
  obtain ⟨_, hzf_b⟩ := h_to_zf b hb_lo hb_hi
  let a' := zerosToHalfK a
  let b' := zerosToHalfK b
  have ha'_eq : mapTuple (liftSym k) (mapTuple (dropSym k) a') = a' := by
    ext i; simp only [coord_mapTuple]; exact liftSym_dropSym hk (zerosToHalfK_zero_free hk4 a i)
  have hb'_eq : mapTuple (liftSym k) (mapTuple (dropSym k) b') = b' := by
    ext i; simp only [coord_mapTuple]; exact liftSym_dropSym hk (zerosToHalfK_zero_free hk4 b i)
  have ha'_lo : (r : ℚ) ≤ pseudoWeight a' := by
    rw [pseudoWeight_zerosToHalfK hk4 heven a]; exact ha_lo
  have ha'_hi : pseudoWeight a' ≤ (r : ℚ) + 1 := by
    rw [pseudoWeight_zerosToHalfK hk4 heven a]; exact ha_hi
  have hb'_lo : (r : ℚ) ≤ pseudoWeight b' := by
    rw [pseudoWeight_zerosToHalfK hk4 heven b]; exact hb_lo
  have hb'_hi : pseudoWeight b' ≤ (r : ℚ) + 1 := by
    rw [pseudoWeight_zerosToHalfK hk4 heven b]; exact hb_hi
  have hda_S : S.Adj (tupleSrc hn (mapTuple (dropSym k) a'))
      (tupleDst hn (mapTuple (dropSym k) a')) := by
    rw [digitSumSubgraph_adj_tupleSrc_tupleDst_iff]
    have hw := pseudoWeight_mapTuple_liftSym hk (mapTuple (dropSym k) a')
    rw [ha'_eq] at hw
    have hq1 : ((r - n : ℕ) : ℚ) ≤ (digitSum (mapTuple (dropSym k) a') : ℚ) := by
      rw [Nat.cast_sub hr_lo]; linarith
    have hq2 : (digitSum (mapTuple (dropSym k) a') : ℚ) ≤ (((r - n + 1 : ℕ) : ℚ)) := by
      rw [Nat.cast_add, Nat.cast_sub hr_lo, Nat.cast_one]; linarith
    exact ⟨by exact_mod_cast hq1, by exact_mod_cast hq2⟩
  have hdb_S : S.Adj (tupleSrc hn (mapTuple (dropSym k) b'))
      (tupleDst hn (mapTuple (dropSym k) b')) := by
    rw [digitSumSubgraph_adj_tupleSrc_tupleDst_iff]
    have hw := pseudoWeight_mapTuple_liftSym hk (mapTuple (dropSym k) b')
    rw [hb'_eq] at hw
    have hq1 : ((r - n : ℕ) : ℚ) ≤ (digitSum (mapTuple (dropSym k) b') : ℚ) := by
      rw [Nat.cast_sub hr_lo]; linarith
    have hq2 : (digitSum (mapTuple (dropSym k) b') : ℚ) ≤ (((r - n + 1 : ℕ) : ℚ)) := by
      rw [Nat.cast_add, Nat.cast_sub hr_lo, Nat.cast_one]; linarith
    exact ⟨by exact_mod_cast hq1, by exact_mod_cast hq2⟩
  have hreach_S := hS_sc
    ⟨tupleDst hn (mapTuple (dropSym k) a'), S.tail_vert hda_S⟩
    ⟨tupleSrc hn (mapTuple (dropSym k) b'), S.head_vert hdb_S⟩
  have hrt_P := reflTransGen_map_of_coe (mapTuple (liftSym k)) hmap_S_to_P
    (S.tail_vert hda_S) (S.head_vert hdb_S) hreach_S
  rw [← tupleDst_mapTuple hn (liftSym k), ha'_eq,
    ← tupleSrc_mapTuple hn (liftSym k), hb'_eq] at hrt_P
  have ha'_adj : P.Adj (tupleSrc hn a') (tupleDst hn a') := by
    rw [← ha'_eq, tupleSrc_mapTuple, tupleDst_mapTuple]
    exact hmap_S_to_P hda_S
  exact (ha_zf.trans ha'_adj (.inr hrt_P)).trans
    (by rw [← hb'_eq, tupleSrc_mapTuple, tupleDst_mapTuple]; exact hmap_S_to_P hdb_S) hzf_b

end Lemma5_5_And_Theorem5_6

section Lemma5_7_And_Theorem5_8_And_Corollary5_9

private def zeroCount {k n : ℕ} (a : KTuple k n) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ coord a i = 0).card

private lemma zeroCount_updateCoord_ne_zero {k n : ℕ} (a : KTuple k n) (pos : Fin n)
    (ha0 : coord a pos = 0) {y : ZMod k} (hy : y ≠ 0) :
    zeroCount (updateCoord a pos y) + 1 = zeroCount a := by
  classical
  have hsplit (b : KTuple k n) :
      zeroCount b =
        (Finset.univ.erase pos |>.filter fun i : Fin n ↦ coord b i = 0).card +
          (if coord b pos = 0 then 1 else 0) := by
    rw[zeroCount, ← Finset.insert_erase (Finset.mem_univ pos), Finset.filter_insert]
    split_ifs <;> simp[Finset.card_insert_of_notMem]
  have herase :
      (Finset.univ.erase pos |>.filter fun i : Fin n ↦ coord (updateCoord a pos y) i = 0) =
        (Finset.univ.erase pos |>.filter fun i : Fin n ↦ coord a i = 0) := by
    ext i; simp only[Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
      and_congr_right_iff]
    intro hne; simp[hne]
  rw[hsplit (updateCoord a pos y), hsplit a, herase]
  simp[ha0, hy]

private lemma pseudoWeight_replace_zero_half_plus {k n : ℕ} (hk : 3 ≤ k) (hodd : Odd k)
    (a : KTuple k n) (pos : Fin n) (ha0 : coord a pos = 0) :
    pseudoWeight (updateCoord a pos (((k + 1) / 2 : ℕ) : ZMod k)) =
      pseudoWeight a + 1 / 2 := by
  have : NeZero k := ⟨by omega⟩
  have hlt : (k + 1) / 2 < k := by omega
  have hnz : (((k + 1) / 2 : ℕ) : ZMod k) ≠ 0 := by
    intro h0; have := congrArg ZMod.val h0
    rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at this; omega
  have hv : (((k + 1) / 2 : ℕ) : ZMod k).val = (k + 1) / 2 := ZMod.val_natCast_of_lt hlt
  have hsym0 : pseudoSymbolWeight k (0 : ZMod k) = (k : ℚ) / 2 := pseudoSymbolWeight_zero k
  have hsym1 : pseudoSymbolWeight k (((k + 1) / 2 : ℕ) : ZMod k) = ((k + 1) / 2 : ℕ) := by
    rw [pseudoSymbolWeight_of_ne_zero hnz, hv]
  have h2 := pseudoWeight_updateCoord a pos (((k + 1) / 2 : ℕ) : ZMod k)
  rw [ha0, hsym0, hsym1] at h2
  have hdiv_q : (((k + 1) / 2 : ℕ) : ℚ) = ((k : ℚ) + 1) / 2 := by
    rcases hodd with ⟨c, rfl⟩
    have hdiv : (2 * c + 1 + 1) / 2 = c + 1 := by omega
    rw [hdiv]; push_cast; ring
  linarith

private lemma pseudoWeight_replace_zero_half_minus {k n : ℕ} (hk : 3 ≤ k) (hodd : Odd k)
    (a : KTuple k n) (pos : Fin n) (ha0 : coord a pos = 0) :
    pseudoWeight (updateCoord a pos (((k - 1) / 2 : ℕ) : ZMod k)) =
      pseudoWeight a - 1 / 2 := by
  have : NeZero k := ⟨by omega⟩
  have hlt : (k - 1) / 2 < k := by omega
  have hnz : (((k - 1) / 2 : ℕ) : ZMod k) ≠ 0 := by
    intro h0; have := congrArg ZMod.val h0
    rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at this; omega
  have hv : (((k - 1) / 2 : ℕ) : ZMod k).val = (k - 1) / 2 := ZMod.val_natCast_of_lt hlt
  have hsym0 : pseudoSymbolWeight k (0 : ZMod k) = (k : ℚ) / 2 := pseudoSymbolWeight_zero k
  have hsym1 : pseudoSymbolWeight k (((k - 1) / 2 : ℕ) : ZMod k) = ((k - 1) / 2 : ℕ) := by
    rw [pseudoSymbolWeight_of_ne_zero hnz, hv]
  have h2 := pseudoWeight_updateCoord a pos (((k - 1) / 2 : ℕ) : ZMod k)
  rw [ha0, hsym0, hsym1] at h2
  have hdiv_q : (((k - 1) / 2 : ℕ) : ℚ) = ((k : ℚ) - 1) / 2 := by
    rcases hodd with ⟨c, rfl⟩
    have hdiv : (2 * c + 1 - 1) / 2 = c := by omega
    rw [hdiv]; push_cast; ring
  linarith

private lemma odd_zero_free_path_aux {k n : ℕ} (hk : 3 ≤ k) (hodd : Odd k)
    (hn : 2 ≤ n) (r : ℚ) :
    ∀ m : ℕ,
      (∀ a : KTuple k n, zeroCount a = m → pseudoWeight a = r →
        ∃ a' : KTuple k n, (∀ i : Fin n, coord a' i ≠ 0) ∧
          (r ≤ pseudoWeight a' ∧ pseudoWeight a' ≤ r + 1 / 2) ∧
          EdgeReachable (pseudoWeightSubgraph (k := k) hn r (r + 1 / 2)) hn a a') ∧
      (∀ b : KTuple k n, zeroCount b = m → pseudoWeight b = r + 1 / 2 →
        ∃ b' : KTuple k n, (∀ i : Fin n, coord b' i ≠ 0) ∧
          (r ≤ pseudoWeight b' ∧ pseudoWeight b' ≤ r + 1 / 2) ∧
          EdgeReachable (pseudoWeightSubgraph (k := k) hn r (r + 1 / 2)) hn b' b) := by
  let P := pseudoWeightSubgraph (k := k) hn r (r + 1 / 2)
  have hplus_nz : (((k + 1) / 2 : ℕ) : ZMod k) ≠ 0 := by
    intro h0; have := congrArg ZMod.val h0
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at this; omega
  have hminus_nz : (((k - 1) / 2 : ℕ) : ZMod k) ≠ 0 := by
    intro h0; have := congrArg ZMod.val h0
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at this; omega
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    refine ⟨?_, ?_⟩
    · intro a hm ha
      rcases eq_or_ne m 0 with rfl | hm_ne0
      · refine ⟨a, fun i ↦ ?_, ⟨by linarith, by linarith⟩, .refl P hn a⟩
        by_contra hi0
        have hpos : 0 < zeroCount a := Finset.card_pos.mpr ⟨i, by simp [hi0]⟩
        omega
      · obtain ⟨p, hp0⟩ : ∃ p : Fin n, coord a p = 0 := by
          obtain ⟨p, hp⟩ := Finset.card_pos.mp (show 0 < zeroCount a by omega)
          exact ⟨p, (Finset.mem_filter.mp hp).2⟩
        let a₁ := updateCoord a p (((k + 1) / 2 : ℕ) : ZMod k)
        have ha₁_w : pseudoWeight a₁ = r + 1 / 2 := by
          rw [pseudoWeight_replace_zero_half_plus hk hodd a p hp0, ha]
        have ha₁_zc : zeroCount a₁ + 1 = m := by
          rw [← hm]; exact zeroCount_updateCoord_ne_zero a p hp0 hplus_nz
        obtain ⟨ha_a₁, _⟩ :=
          lemma_one_change hn pseudoWeight (isPermutationAgnostic_pseudoWeight k n)
          (by linarith : r ≤ r + 1 / 2) ha ha₁_w p (fun i hip ↦ by simp [a₁, hip])
        rcases eq_or_ne (zeroCount a₁) 0 with hzc1 | hzc1_ne0
        · refine ⟨a₁, fun i ↦ ?_, ⟨by linarith, by linarith⟩, ha_a₁⟩
          by_contra hi0
          have hpos : 0 < zeroCount a₁ := Finset.card_pos.mpr ⟨i, by simp [hi0]⟩
          omega
        · obtain ⟨q, hq0⟩ : ∃ q : Fin n, coord a₁ q = 0 := by
            obtain ⟨q, hq⟩ := Finset.card_pos.mp (show 0 < zeroCount a₁ by omega)
            exact ⟨q, (Finset.mem_filter.mp hq).2⟩
          let a₂ := updateCoord a₁ q (((k - 1) / 2 : ℕ) : ZMod k)
          have ha₂_w : pseudoWeight a₂ = r := by
            rw [pseudoWeight_replace_zero_half_minus hk hodd a₁ q hq0, ha₁_w]; ring
          have ha₂_zc : zeroCount a₂ + 2 = m := by
            have hzc2 : zeroCount a₂ + 1 = zeroCount a₁ :=
              zeroCount_updateCoord_ne_zero a₁ q hq0 hminus_nz
            omega
          obtain ⟨_, ha₁_a₂⟩ := lemma_one_change hn pseudoWeight
            (isPermutationAgnostic_pseudoWeight k n) (by linarith : r ≤ r + 1 / 2)
            ha₂_w ha₁_w q (fun i hiq ↦ by simp [a₂, hiq])
          obtain ⟨a', ha'_zf, ha'_in, ha₂_a'⟩ := (ih (zeroCount a₂) (by omega)).1 a₂ rfl ha₂_w
          have ha₁_adj : P.Adj (tupleSrc hn a₁) (tupleDst hn a₁) :=
            (pseudoWeightSubgraph_adj_tupleSrc_tupleDst_iff hn r (r + 1 / 2) a₁).mpr
              ⟨by linarith, by linarith⟩
          have ha₂_adj : P.Adj (tupleSrc hn a₂) (tupleDst hn a₂) :=
            (pseudoWeightSubgraph_adj_tupleSrc_tupleDst_iff hn r (r + 1 / 2) a₂).mpr
              ⟨by linarith, by linarith⟩
          exact ⟨a', ha'_zf, ha'_in, (ha_a₁.trans ha₁_adj ha₁_a₂).trans ha₂_adj ha₂_a'⟩
    · intro b hm hb
      rcases eq_or_ne m 0 with rfl | hm_ne0
      · refine ⟨b, fun i ↦ ?_, ⟨by linarith, by linarith⟩, .refl P hn b⟩
        by_contra hi0
        have hpos : 0 < zeroCount b := Finset.card_pos.mpr ⟨i, by simp [hi0]⟩
        omega
      · obtain ⟨p, hp0⟩ : ∃ p : Fin n, coord b p = 0 := by
          obtain ⟨p, hp⟩ := Finset.card_pos.mp (show 0 < zeroCount b by omega)
          exact ⟨p, (Finset.mem_filter.mp hp).2⟩
        let b₁ := updateCoord b p (((k - 1) / 2 : ℕ) : ZMod k)
        have hb₁_w : pseudoWeight b₁ = r := by
          rw [pseudoWeight_replace_zero_half_minus hk hodd b p hp0, hb]; ring
        have hb₁_zc : zeroCount b₁ + 1 = m := by
          rw [← hm]; exact zeroCount_updateCoord_ne_zero b p hp0 hminus_nz
        obtain ⟨hb₁_b, _⟩ :=
          lemma_one_change hn pseudoWeight (isPermutationAgnostic_pseudoWeight k n)
          (by linarith : r ≤ r + 1 / 2) hb₁_w hb p (fun i hip ↦ by simp [b₁, hip])
        rcases eq_or_ne (zeroCount b₁) 0 with hzc1 | hzc1_ne0
        · refine ⟨b₁, fun i ↦ ?_, ⟨by linarith, by linarith⟩, hb₁_b⟩
          by_contra hi0
          have hpos : 0 < zeroCount b₁ := Finset.card_pos.mpr ⟨i, by simp [hi0]⟩
          omega
        · obtain ⟨q, hq0⟩ : ∃ q : Fin n, coord b₁ q = 0 := by
            obtain ⟨q, hq⟩ := Finset.card_pos.mp (show 0 < zeroCount b₁ by omega)
            exact ⟨q, (Finset.mem_filter.mp hq).2⟩
          let b₂ := updateCoord b₁ q (((k + 1) / 2 : ℕ) : ZMod k)
          have hb₂_w : pseudoWeight b₂ = r + 1 / 2 := by
            rw [pseudoWeight_replace_zero_half_plus hk hodd b₁ q hq0, hb₁_w]
          have hb₂_zc : zeroCount b₂ + 2 = m := by
            have hzc2 : zeroCount b₂ + 1 = zeroCount b₁ :=
              zeroCount_updateCoord_ne_zero b₁ q hq0 hplus_nz
            omega
          obtain ⟨_, hb₂_b₁⟩ := lemma_one_change hn pseudoWeight
            (isPermutationAgnostic_pseudoWeight k n) (by linarith : r ≤ r + 1 / 2)
            hb₁_w hb₂_w q (fun i hiq ↦ by simp [b₂, hiq])
          obtain ⟨b', hb'_zf, hb'_in, hb'_b₂⟩ := (ih (zeroCount b₂) (by omega)).2 b₂ rfl hb₂_w
          have hb₂_adj : P.Adj (tupleSrc hn b₂) (tupleDst hn b₂) :=
            (pseudoWeightSubgraph_adj_tupleSrc_tupleDst_iff hn r (r + 1 / 2) b₂).mpr
              ⟨by linarith, by linarith⟩
          have hb₁_adj : P.Adj (tupleSrc hn b₁) (tupleDst hn b₁) :=
            (pseudoWeightSubgraph_adj_tupleSrc_tupleDst_iff hn r (r + 1 / 2) b₁).mpr
              ⟨by linarith, by linarith⟩
          exact ⟨b', hb'_zf, hb'_in, (hb'_b₂.trans hb₂_adj hb₂_b₁).trans hb₁_adj hb₁_b⟩

/-- Lemma 5.7: if $n \ge 2$ and $k > 2$ is odd, then for
any $r \in \mathbb{Q}$ (generalizing the range $n \le r \le n(k - 1)$, $r = t / 2$):
(i) every edge $\mathbf{a}$ of pseudoweight $r$ has a directed path in $P_k^{r, r+1/2}(n-1)$ to a
    zero-free edge $\mathbf{a}'$ in $P_k^{r, r+1/2}(n-1)$, and
(ii) every edge $\mathbf{b}$ of pseudoweight $r + 1/2$ has a directed path in $P_k^{r, r+1/2}(n-1)$
     from a zero-free edge $\mathbf{b}'$ in $P_k^{r, r+1/2}(n-1)$ to $\mathbf{b}$. -/
theorem lemma_k_odd_zero_free_path {k n : ℕ} (hk : 3 ≤ k) (hodd : Odd k)
    (hn : 2 ≤ n) (r : ℚ) :
    (∀ a : KTuple k n, pseudoWeight a = r →
      ∃ a' : KTuple k n, (∀ i : Fin n, coord a' i ≠ 0) ∧
        (r ≤ pseudoWeight a' ∧ pseudoWeight a' ≤ r + 1 / 2) ∧
        EdgeReachable (pseudoWeightSubgraph (k := k) hn r (r + 1 / 2)) hn a a') ∧
    (∀ b : KTuple k n, pseudoWeight b = r + 1 / 2 →
      ∃ b' : KTuple k n, (∀ i : Fin n, coord b' i ≠ 0) ∧
        (r ≤ pseudoWeight b' ∧ pseudoWeight b' ≤ r + 1 / 2) ∧
        EdgeReachable (pseudoWeightSubgraph (k := k) hn r (r + 1 / 2)) hn b' b) :=
  ⟨fun a ha ↦ (odd_zero_free_path_aux hk hodd hn r (zeroCount a)).1 a rfl ha,
   fun b hb ↦ (odd_zero_free_path_aux hk hodd hn r (zeroCount b)).2 b rfl hb⟩

/-- Theorem 5.8: if $n \ge 2$ and $k > 2$ is odd,
then $P_k^{r, r+1}(n-1)$ is Eulerian for every integer $r$ satisfying $n \le r < (k - 1)n$. -/
theorem theorem_P_characteristic_k_odd {k n r : ℕ} [NeZero k] (hk : 3 ≤ k) (hodd : Odd k)
    (hn : 2 ≤ n) (hr_lo : n ≤ r) (hr_hi : r < (k - 1) * n) :
    IsEulerianSubgraph (pseudoWeightSubgraph (k := k) hn r ((r : ℚ) + 1)) := by
  rw [isEulerianSubgraph_iff]
  classical
  have : NeZero (k - 1) := ⟨by omega⟩
  let P := pseudoWeightSubgraph (k := k) hn r ((r : ℚ) + 1)
  let S := digitSumSubgraph (k := k - 1) hn (r - n) (r - n + 1)
  have hsub_ub : r - n < n * ((k - 1) - 1) := by
    have hexp : (k - 1) * n = ((k - 1) - 1) * n + n := by
      calc (k - 1) * n = (((k - 1) - 1) + 1) * n := by congr 1; omega
        _ = ((k - 1) - 1) * n + n := by ring
    have hcomm : ((k - 1) - 1) * n = n * ((k - 1) - 1) := Nat.mul_comm _ _
    omega
  have hS_eul : IsEulerianSubgraph S :=
    theorem_S_characteristic_ii (k := k - 1) (by omega) hn hsub_ub
  obtain ⟨hv_ne, _, hS_sc⟩ := hS_eul
  have hmap_S_to_P :
      ∀ {u v : KTuple (k - 1) (n - 1)}, S.Adj u v →
        P.Adj (mapTuple (liftSym k) u) (mapTuple (liftSym k) v) := by
    intro u v huv
    rw [digitSumSubgraph_adj] at huv
    rw [pseudoWeightSubgraph_adj, edgeTuple_mapTuple hn (liftSym k) u v,
      pseudoWeight_mapTuple_liftSym (by omega)]
    refine ⟨deBruijnAdj_mapTuple (by omega) (liftSym k) huv.1, ?_, ?_⟩
    · have h1 : ((r - n : ℕ) : ℚ) ≤ (digitSum (edgeTuple hn u v) : ℚ) := by
        exact_mod_cast huv.2.1
      rw [Nat.cast_sub hr_lo] at h1
      linarith
    · have h2 : (digitSum (edgeTuple hn u v) : ℚ) ≤ (((r - n + 1 : ℕ) : ℚ)) := by
        exact_mod_cast huv.2.2
      rw [Nat.cast_add, Nat.cast_sub hr_lo, Nat.cast_one] at h2
      linarith
  have hne : Nonempty P.verts := by
    obtain ⟨v₀, hv₀⟩ := hv_ne
    obtain ⟨w, hvw | hvw⟩ := hv₀
    · exact ⟨⟨mapTuple (liftSym k) v₀, P.head_vert (hmap_S_to_P hvw)⟩⟩
    · exact ⟨⟨mapTuple (liftSym k) v₀, P.tail_vert (hmap_S_to_P hvw)⟩⟩
  refine ⟨hne, lemma_P_balanced (k := k) hn _ _, ?_⟩
  apply isStronglyConnected_weightSubgraph_of_edgeReachable hn pseudoWeight
    (pseudoWeightQ_cyclicShift (by omega)) _ _
  have hmono_half : pseudoWeightSubgraph (k := k) hn r ((r : ℚ) + 1 / 2) ≤ P :=
    pseudoWeightSubgraph_mono hn le_rfl (by linarith)
  have hmono2 :
      pseudoWeightSubgraph (k := k) hn ((r : ℚ) + 1 / 2) (((r : ℚ) + 1 / 2) + 1 / 2) ≤ P :=
    pseudoWeightSubgraph_mono hn (by linarith) (by linarith)
  have h_w_cases : ∀ x : KTuple k n, (r : ℚ) ≤ pseudoWeight x → pseudoWeight x ≤ (r : ℚ) + 1 →
      pseudoWeight x = (r : ℚ) ∨ pseudoWeight x = (r : ℚ) + 1 / 2 ∨
        pseudoWeight x = (r : ℚ) + 1 := by
    intro x hx_lo hx_hi
    have h2x := two_mul_pseudoWeight x
    have hle1 : 2 * r ≤ twoPseudoWeight x := by
      have : ((2 * r : ℕ) : ℚ) ≤ (twoPseudoWeight x : ℚ) := by push_cast; linarith
      exact_mod_cast this
    have hle2 : twoPseudoWeight x ≤ 2 * r + 2 := by
      have : (twoPseudoWeight x : ℚ) ≤ ((2 * r + 2 : ℕ) : ℚ) := by push_cast; linarith
      exact_mod_cast this
    have h_cases : twoPseudoWeight x = 2 * r ∨ twoPseudoWeight x = 2 * r + 1 ∨
        twoPseudoWeight x = 2 * r + 2 := by omega
    rcases h_cases with h | h | h
    · left; linarith [show ((twoPseudoWeight x : ℕ) : ℚ) = 2 * (r : ℚ) by
        rw [h]; push_cast; ring]
    · right; left; linarith [show ((twoPseudoWeight x : ℕ) : ℚ) = 2 * (r : ℚ) + 1 by
        rw [h]; push_cast; ring]
    · right; right; linarith [show ((twoPseudoWeight x : ℕ) : ℚ) = 2 * (r : ℚ) + 2 by
        rw [h]; push_cast; ring]
  have h_ex_zf_to : ∀ x : KTuple k n, (r : ℚ) ≤ pseudoWeight x → pseudoWeight x ≤ (r : ℚ) + 1 →
      ∃ x' : KTuple k n, (∀ i : Fin n, coord x' i ≠ 0) ∧
        ((r : ℚ) ≤ pseudoWeight x' ∧ pseudoWeight x' ≤ (r : ℚ) + 1) ∧
        EdgeReachable P hn x x' := by
    intro x hx_lo hx_hi
    by_cases hzf : ∀ i : Fin n, coord x i ≠ 0
    · exact ⟨x, hzf, ⟨hx_lo, hx_hi⟩, .refl P hn x⟩
    · push Not at hzf
      obtain ⟨p, hp0⟩ := hzf
      rcases h_w_cases x hx_lo hx_hi with h0 | h1 | h2
      · obtain ⟨x', hx'_zf, hx'_in, hx_x'⟩ :=
          (odd_zero_free_path_aux hk hodd hn (r : ℚ) (zeroCount x)).1 x rfl h0
        exact ⟨x', hx'_zf, ⟨hx'_in.1, by linarith [hx'_in.2]⟩, EdgeReachable.mono hmono_half hx_x'⟩
      · obtain ⟨x', hx'_zf, hx'_in, hx_x'⟩ :=
          (odd_zero_free_path_aux hk hodd hn ((r : ℚ) + 1 / 2) (zeroCount x)).1 x rfl h1
        exact ⟨x', hx'_zf, ⟨by linarith [hx'_in.1], by linarith [hx'_in.2]⟩,
          EdgeReachable.mono hmono2 hx_x'⟩
      · let x₁ := updateCoord x p (((k - 1) / 2 : ℕ) : ZMod k)
        have hx₁_w : pseudoWeight x₁ = (r : ℚ) + 1 / 2 := by
          rw [pseudoWeight_replace_zero_half_minus hk hodd x p hp0, h2]; ring
        have hx_x₁ : EdgeReachable P hn x x₁ :=
          pseudoWeight_differ_one hn (r : ℚ) ((r : ℚ) + 1) ⟨hx_lo, hx_hi⟩
            ⟨by linarith, by linarith⟩ p (fun i hip ↦ by simp [x₁, hip])
        obtain ⟨x', hx'_zf, hx'_in, hx₁_x'⟩ :=
          (odd_zero_free_path_aux hk hodd hn ((r : ℚ) + 1 / 2) (zeroCount x₁)).1 x₁ rfl hx₁_w
        have hx₁_adj : P.Adj (tupleSrc hn x₁) (tupleDst hn x₁) :=
          (pseudoWeightSubgraph_adj_tupleSrc_tupleDst_iff hn r ((r : ℚ) + 1) x₁).mpr
            ⟨by linarith, by linarith⟩
        exact ⟨x', hx'_zf, ⟨by linarith [hx'_in.1], by linarith [hx'_in.2]⟩,
          hx_x₁.trans hx₁_adj (EdgeReachable.mono hmono2 hx₁_x')⟩
  have h_ex_zf_from : ∀ y : KTuple k n, (r : ℚ) ≤ pseudoWeight y → pseudoWeight y ≤ (r : ℚ) + 1 →
      ∃ y' : KTuple k n, (∀ i : Fin n, coord y' i ≠ 0) ∧
        ((r : ℚ) ≤ pseudoWeight y' ∧ pseudoWeight y' ≤ (r : ℚ) + 1) ∧
        EdgeReachable P hn y' y := by
    intro y hy_lo hy_hi
    by_cases hzf : ∀ i : Fin n, coord y i ≠ 0
    · exact ⟨y, hzf, ⟨hy_lo, hy_hi⟩, .refl P hn y⟩
    · push Not at hzf
      obtain ⟨p, hp0⟩ := hzf
      rcases h_w_cases y hy_lo hy_hi with h0 | h1 | h2
      · let y₁ := updateCoord y p (((k + 1) / 2 : ℕ) : ZMod k)
        have hy₁_w : pseudoWeight y₁ = (r : ℚ) + 1 / 2 := by
          rw [pseudoWeight_replace_zero_half_plus hk hodd y p hp0, h0]
        have hy₁_y : EdgeReachable P hn y₁ y :=
          pseudoWeight_differ_one hn (r : ℚ) ((r : ℚ) + 1) ⟨by linarith, by linarith⟩
            ⟨hy_lo, hy_hi⟩ p (fun i hip ↦ by simp [y₁, hip])
        obtain ⟨y', hy'_zf, hy'_in, hy'_y₁⟩ :=
          (odd_zero_free_path_aux hk hodd hn (r : ℚ) (zeroCount y₁)).2 y₁ rfl hy₁_w
        have hy₁_adj : P.Adj (tupleSrc hn y₁) (tupleDst hn y₁) :=
          (pseudoWeightSubgraph_adj_tupleSrc_tupleDst_iff hn r ((r : ℚ) + 1) y₁).mpr
            ⟨by linarith, by linarith⟩
        exact ⟨y', hy'_zf, ⟨hy'_in.1, by linarith [hy'_in.2]⟩,
          (EdgeReachable.mono hmono_half hy'_y₁).trans hy₁_adj hy₁_y⟩
      · obtain ⟨y', hy'_zf, hy'_in, hy'_y⟩ :=
          (odd_zero_free_path_aux hk hodd hn (r : ℚ) (zeroCount y)).2 y rfl h1
        exact ⟨y', hy'_zf, ⟨hy'_in.1, by linarith [hy'_in.2]⟩, EdgeReachable.mono hmono_half hy'_y⟩
      · obtain ⟨y', hy'_zf, hy'_in, hy'_y⟩ :=
          (odd_zero_free_path_aux hk hodd hn ((r : ℚ) + 1 / 2) (zeroCount y)).2 y rfl
            (by linarith)
        exact ⟨y', hy'_zf, ⟨by linarith [hy'_in.1], by linarith [hy'_in.2]⟩,
          EdgeReachable.mono hmono2 hy'_y⟩
  intro a b ha_lo ha_hi hb_lo hb_hi
  obtain ⟨a', ha'_zf, ha'_in, ha_a'⟩ := h_ex_zf_to a ha_lo ha_hi
  obtain ⟨b', hb'_zf, hb'_in, hb'_b⟩ := h_ex_zf_from b hb_lo hb_hi
  have ha'_eq : mapTuple (liftSym k) (mapTuple (dropSym k) a') = a' := by
    ext i; simp only [coord_mapTuple]; exact liftSym_dropSym (by omega) (ha'_zf i)
  have hb'_eq : mapTuple (liftSym k) (mapTuple (dropSym k) b') = b' := by
    ext i; simp only [coord_mapTuple]; exact liftSym_dropSym (by omega) (hb'_zf i)
  have hda_S : S.Adj (tupleSrc hn (mapTuple (dropSym k) a'))
      (tupleDst hn (mapTuple (dropSym k) a')) := by
    rw [digitSumSubgraph_adj_tupleSrc_tupleDst_iff]
    have hw := pseudoWeight_mapTuple_liftSym (by omega) (mapTuple (dropSym k) a')
    rw [ha'_eq] at hw
    have hq1 : ((r - n : ℕ) : ℚ) ≤ (digitSum (mapTuple (dropSym k) a') : ℚ) := by
      rw [Nat.cast_sub hr_lo]; linarith [ha'_in.1]
    have hq2 : (digitSum (mapTuple (dropSym k) a') : ℚ) ≤ (((r - n + 1 : ℕ) : ℚ)) := by
      rw [Nat.cast_add, Nat.cast_sub hr_lo, Nat.cast_one]; linarith [ha'_in.2]
    exact ⟨by exact_mod_cast hq1, by exact_mod_cast hq2⟩
  have hdb_S : S.Adj (tupleSrc hn (mapTuple (dropSym k) b'))
      (tupleDst hn (mapTuple (dropSym k) b')) := by
    rw [digitSumSubgraph_adj_tupleSrc_tupleDst_iff]
    have hw := pseudoWeight_mapTuple_liftSym (by omega) (mapTuple (dropSym k) b')
    rw [hb'_eq] at hw
    have hq1 : ((r - n : ℕ) : ℚ) ≤ (digitSum (mapTuple (dropSym k) b') : ℚ) := by
      rw [Nat.cast_sub hr_lo]; linarith [hb'_in.1]
    have hq2 : (digitSum (mapTuple (dropSym k) b') : ℚ) ≤ (((r - n + 1 : ℕ) : ℚ)) := by
      rw [Nat.cast_add, Nat.cast_sub hr_lo, Nat.cast_one]; linarith [hb'_in.2]
    exact ⟨by exact_mod_cast hq1, by exact_mod_cast hq2⟩
  have hreach_S := hS_sc
    ⟨tupleDst hn (mapTuple (dropSym k) a'), S.tail_vert hda_S⟩
    ⟨tupleSrc hn (mapTuple (dropSym k) b'), S.head_vert hdb_S⟩
  have hrt_P := reflTransGen_map_of_coe (mapTuple (liftSym k)) hmap_S_to_P
    (S.tail_vert hda_S) (S.head_vert hdb_S) hreach_S
  rw [← tupleDst_mapTuple hn (liftSym k), ha'_eq,
    ← tupleSrc_mapTuple hn (liftSym k), hb'_eq] at hrt_P
  have ha'_adj : P.Adj (tupleSrc hn a') (tupleDst hn a') := by
    rw [← ha'_eq, tupleSrc_mapTuple, tupleDst_mapTuple]
    exact hmap_S_to_P hda_S
  exact (ha_a'.trans ha'_adj (.inr hrt_P)).trans
    (by rw [← hb'_eq, tupleSrc_mapTuple, tupleDst_mapTuple]; exact hmap_S_to_P hdb_S) hb'_b

private lemma exists_tuple_pseudoWeight_nat {k n w : ℕ} (hk : 3 ≤ k) (hn : 2 ≤ n)
    (hw_lo : n ≤ w) (hw_hi : w ≤ (k - 1) * n) :
    ∃ a : KTuple k n, pseudoWeight a = (w : ℚ) := by
  have hk2_pos : 0 < k - 2 := by omega
  by_cases hw_top : w = (k - 1) * n
  · subst hw_top
    refine ⟨tupleOfFn fun _ : Fin n ↦ ((k - 1 : ℕ) : ZMod k), ?_⟩
    have hcast : ((2 * ((k - 1) * n) : ℕ) : ℚ) / 2 = (((k - 1) * n : ℕ) : ℚ) := by
      push_cast; ring
    rw [← hcast, pseudoWeight_eq_iff_twoPseudoWeight_eq]
    simp [twoPseudoWeight_def,
      twoPseudoSymbolWeight_natCast hk (k - 1) (by omega) (by omega)]
    ring
  · have h_ub : w - n < (k - 2) * n := by
      have hexp : (k - 1) * n = (k - 2) * n + n := by
        rw [show k - 1 = (k - 2) + 1 by omega, Nat.add_mul, Nat.one_mul]
      omega
    let s := (w - n) / (k - 2)
    let u := (w - n) % (k - 2) + 1
    have hs_lt : s < n := Nat.div_lt_of_lt_mul h_ub
    have hu_lo : 1 ≤ u := by dsimp [u]; omega
    have hu_hi : u ≤ k - 2 := by
      have := Nat.mod_lt (w - n) hk2_pos; dsimp [u]; omega
    have hdiv := Nat.div_add_mod (w - n) (k - 2)
    have hw_decomp : w = n + s * (k - 2) + u - 1 := by
      dsimp [s, u]
      have hcomm : (k - 2) * ((w - n) / (k - 2)) = ((w - n) / (k - 2)) * (k - 2) :=
        Nat.mul_comm _ _
      omega
    refine ⟨blockTuple3 (n := n) s ((k - 1 : ℕ) : ZMod k) (u : ZMod k) 1, ?_⟩
    have hcast : ((2 * w : ℕ) : ℚ) / 2 = (w : ℚ) := by push_cast; ring
    rw [← hcast, pseudoWeight_eq_iff_twoPseudoWeight_eq, twoPseudoWeight_blockTuple3 s hs_lt,
      twoPseudoSymbolWeight_natCast hk (k - 1) (by omega) (by omega),
      twoPseudoSymbolWeight_natCast hk u hu_lo (by omega), twoPseudoSymbolWeight_one hk]
    have hmul : s * (2 * (k - 1)) = 2 * (s * (k - 2)) + 2 * s := by
      have hkm : k - 1 = (k - 2) + 1 := by omega
      rw [hkm]; ring
    omega

private lemma edgeReachable_of_isStronglyConnected {k n : ℕ} {hn : 2 ≤ n}
    {H : (deBruijnDigraph (ZMod k) (n - 1)).Subgraph} (hsc : H.coe.IsStronglyConnected)
    {a b : KTuple k n}
    (ha : H.Adj (tupleSrc hn a) (tupleDst hn a))
    (hb : H.Adj (tupleSrc hn b) (tupleDst hn b)) :
    EdgeReachable H hn a b :=
  .inr (reflTransGen_map_of_coe id (fun h ↦ h) _ _
    (hsc ⟨tupleDst hn a, H.tail_vert ha⟩ ⟨tupleSrc hn b, H.head_vert hb⟩))

/-- Corollary 5.9: if $n \ge 2$, $k > 2$, and
$n \le r < s \le (k - 1)n$ with $r, s \in \mathbb{Z}$, then $P_k^{r,s}(n-1)$ is Eulerian. -/
theorem corollary_P_characteristic {k n r s : ℕ} [NeZero k] (hk : 3 ≤ k) (hn : 2 ≤ n)
    (hr_lo : n ≤ r) (hrs : r < s) (hs_hi : s ≤ (k - 1) * n) :
    IsEulerianSubgraph (pseudoWeightSubgraph (k := k) hn r s) := by
  have hstep : ∀ w : ℕ, w < (k - 1) * n → n ≤ w →
      IsEulerianSubgraph (pseudoWeightSubgraph (k := k) hn w ((w : ℚ) + 1)) := by
    intro w hw_hi hw_lo
    rcases Nat.even_or_odd k with heven | hodd
    · exact theorem_P_characteristic_k_even (by omega) heven hn hw_lo hw_hi
    · exact theorem_P_characteristic_k_odd hk hodd hn hw_lo hw_hi
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hrs
  subst hd
  induction d with
  | zero =>
    have h1 : (((r + 0 + 1 : ℕ) : ℚ)) = (r : ℚ) + 1 := by push_cast; ring
    rw [h1]
    exact hstep r (by omega) hr_lo
  | succ d ih =>
    let w : ℕ := r + d + 1
    let P := pseudoWeightSubgraph (k := k) hn r (((r + (d + 1) + 1 : ℕ) : ℚ))
    let P₁ := pseudoWeightSubgraph (k := k) hn r (w : ℚ)
    let P₂ := pseudoWeightSubgraph (k := k) hn (w : ℚ) ((w : ℚ) + 1)
    have hleft : IsEulerianSubgraph P₁ := ih (by omega) (by omega)
    have hright : IsEulerianSubgraph P₂ := hstep w (by omega) (by omega)
    obtain ⟨_, _, hleft_sc⟩ := hleft
    obtain ⟨_, _, hright_sc⟩ := hright
    obtain ⟨c, hc⟩ := exists_tuple_pseudoWeight_nat hk hn (by omega : n ≤ w) (by omega)
    have hrw : (r : ℚ) ≤ (w : ℚ) := by dsimp [w]; push_cast; linarith
    have hw_top : ((r + (d + 1) + 1 : ℕ) : ℚ) = (w : ℚ) + 1 := by
      dsimp [w]; push_cast; ring
    have hc_adj : P.Adj (tupleSrc hn c) (tupleDst hn c) :=
      (pseudoWeightSubgraph_adj_tupleSrc_tupleDst_iff hn _ _ c).mpr
        ⟨by rw [hc]; exact hrw, by rw [hc, hw_top]; linarith⟩
    have hc_adj1 : P₁.Adj (tupleSrc hn c) (tupleDst hn c) :=
      (pseudoWeightSubgraph_adj_tupleSrc_tupleDst_iff hn _ _ c).mpr ⟨hc ▸ hrw, le_of_eq hc⟩
    have hc_adj2 : P₂.Adj (tupleSrc hn c) (tupleDst hn c) :=
      (pseudoWeightSubgraph_adj_tupleSrc_tupleDst_iff hn _ _ c).mpr ⟨le_of_eq hc.symm, by linarith⟩
    have hP1_le : P₁ ≤ P := pseudoWeightSubgraph_mono hn le_rfl (by rw [hw_top]; linarith)
    have hP2_le : P₂ ≤ P := pseudoWeightSubgraph_mono hn hrw (le_of_eq hw_top.symm)
    have hbridge : ∀ x : KTuple k n,
        (r : ℚ) ≤ pseudoWeight x → pseudoWeight x ≤ ((r + (d + 1) + 1 : ℕ) : ℚ) →
        EdgeReachable P hn x c ∧ EdgeReachable P hn c x := by
      intro x hx_lo hx_hi
      by_cases hle : pseudoWeight x ≤ (w : ℚ)
      · have hx_adj1 : P₁.Adj (tupleSrc hn x) (tupleDst hn x) :=
          (pseudoWeightSubgraph_adj_tupleSrc_tupleDst_iff hn _ _ x).mpr ⟨hx_lo, hle⟩
        exact
          ⟨EdgeReachable.mono hP1_le
            (edgeReachable_of_isStronglyConnected hleft_sc hx_adj1 hc_adj1),
           EdgeReachable.mono hP1_le
            (edgeReachable_of_isStronglyConnected hleft_sc hc_adj1 hx_adj1)⟩
      · have hx_adj2 : P₂.Adj (tupleSrc hn x) (tupleDst hn x) :=
          (pseudoWeightSubgraph_adj_tupleSrc_tupleDst_iff hn _ _ x).mpr
            ⟨by linarith, hw_top ▸ hx_hi⟩
        exact
          ⟨EdgeReachable.mono hP2_le
            (edgeReachable_of_isStronglyConnected hright_sc hx_adj2 hc_adj2),
           EdgeReachable.mono hP2_le
            (edgeReachable_of_isStronglyConnected hright_sc hc_adj2 hx_adj2)⟩
    rw [isEulerianSubgraph_iff]
    classical
    refine ⟨⟨⟨tupleSrc hn c, P.head_vert hc_adj⟩⟩, lemma_P_balanced (k := k) hn _ _, ?_⟩
    apply isStronglyConnected_weightSubgraph_of_edgeReachable hn pseudoWeight
      (pseudoWeightQ_cyclicShift (by omega)) _ _
    intro a b ha_lo ha_hi hb_lo hb_hi
    exact (hbridge a ha_lo ha_hi).1.trans hc_adj (hbridge b hb_lo hb_hi).2

/-- Result 5.1 (`\label{result:old_P_lemma}`, Mitchell--Wild 2025): for $k > 2$ and $n \ge 2$,
the sub-average pseudoweight subdigraph $P_k^{n, s}(n-1)$ is Eulerian, where
$s = (nk - 1) / 2$ if $k$ is odd and $s = (nk - 2) / 2$ if $k$ is even. -/
theorem lemma_old_P_lemma {k n : ℕ} [NeZero k] (hk : 3 ≤ k) (hn : 2 ≤ n) :
    let s : ℚ := if Odd k then ((n : ℚ) * (k : ℚ) - 1) / 2 else ((n : ℚ) * (k : ℚ) - 2) / 2
    IsEulerianSubgraph (pseudoWeightSubgraph (k := k) hn n s) := by
  intro s
  rcases Nat.even_or_odd k with heven | hodd
  · have hnoteven : ¬Odd k := Nat.not_odd_iff_even.mpr heven
    have hk4 : 4 ≤ k := by rcases heven with ⟨c, rfl⟩; omega
    obtain ⟨ck, rfl⟩ := heven
    have hck2 : 2 ≤ ck := by omega
    let s₀ : ℕ := n * ck - 1
    have hs_eq : s = (s₀ : ℚ) := by
      dsimp [s, s₀]
      split_ifs
      rw [Nat.cast_sub (by nlinarith : 1 ≤ n * ck)]
      push_cast; ring
    have hs₀_lo : n < s₀ := by
      have h2n : 2 * n ≤ n * ck := by nlinarith
      dsimp [s₀]; omega
    have hs₀_hi : s₀ ≤ (ck + ck - 1) * n := by
      dsimp [s₀]
      have h1 : 1 ≤ n * ck := by nlinarith
      have h2 : n * ck ≤ (ck + ck - 1) * n := by
        have hck_le : ck ≤ ck + ck - 1 := by omega
        calc n * ck = ck * n := Nat.mul_comm n ck
          _ ≤ (ck + ck - 1) * n := Nat.mul_le_mul_right n hck_le
      omega
    rw [hs_eq]
    exact corollary_P_characteristic hk hn le_rfl hs₀_lo hs₀_hi
  · rcases Nat.even_or_odd n with ⟨cn, hcn⟩ | ⟨cn, hcn⟩
    · let w : ℕ := cn * k - 1
      have hcn1 : 1 ≤ cn := by omega
      have hwk_pos : 1 ≤ cn * k := by nlinarith
      have hs_eq : s = (w : ℚ) + 1 / 2 := by
        dsimp [s, w]
        rw [hcn]
        split_ifs
        rw [Nat.cast_sub hwk_pos]
        push_cast; ring
      have hw_lo : n ≤ w := by
        have h3 : 3 * cn ≤ cn * k := by nlinarith
        dsimp [w]; omega
      have hw_hi : w < (k - 1) * n := by
        dsimp [w]
        have hdiff : cn * k + (k - 2) * cn = (k - 1) * n := by
          rw [hcn]
          calc cn * k + (k - 2) * cn
              = cn * ((k - 2) + 2) + (k - 2) * cn := by congr 2; omega
            _ = ((k - 2) + 1) * (cn + cn) := by ring
            _ = (k - 1) * (cn + cn) := by congr 1; omega
        have hk2 : 1 ≤ k - 2 := by omega
        have hpos : 1 ≤ (k - 2) * cn := by nlinarith
        omega
      have hPw_eul : IsEulerianSubgraph (pseudoWeightSubgraph (k := k) hn n w) := by
        by_cases heq : n = w
        · rw [← heq]
          exact isEulerian_pseudoWeight_case_i hk hn n (.inl rfl)
        · exact corollary_P_characteristic hk hn le_rfl (by omega) (by omega)
      rw [hs_eq]
      let P := pseudoWeightSubgraph (k := k) hn (n : ℚ) ((w : ℚ) + 1 / 2)
      let Pw := pseudoWeightSubgraph (k := k) hn (n : ℚ) (w : ℚ)
      have hPw_le : Pw ≤ P := pseudoWeightSubgraph_mono hn le_rfl (by linarith)
      obtain ⟨hne_w, _, hsc_w⟩ := hPw_eul
      have hne : Nonempty P.verts := by
        obtain ⟨v, hv⟩ := hne_w
        exact ⟨⟨v, hPw_le.1 hv⟩⟩
      rw [isEulerianSubgraph_iff]
      classical
      refine ⟨hne, lemma_P_balanced (k := k) hn _ _, ?_⟩
      apply isStronglyConnected_weightSubgraph_of_edgeReachable hn pseudoWeight
        (pseudoWeightQ_cyclicShift (by omega)) _ _
      have h_to_Pw : ∀ x : KTuple k n,
          (n : ℚ) ≤ pseudoWeight x → pseudoWeight x ≤ (w : ℚ) + 1 / 2 →
          ∃ x' : KTuple k n,
            ((n : ℚ) ≤ pseudoWeight x' ∧ pseudoWeight x' ≤ (w : ℚ)) ∧
            EdgeReachable P hn x x' ∧ EdgeReachable P hn x' x := by
        intro x hx_lo hx_hi
        by_cases hle : pseudoWeight x ≤ (w : ℚ)
        · exact ⟨x, ⟨hx_lo, hle⟩, .refl P hn x, .refl P hn x⟩
        · have hx_w : pseudoWeight x = (w : ℚ) + 1 / 2 := by
            have h2x := two_mul_pseudoWeight x
            have hlt_q : ((2 * w : ℕ) : ℚ) < (twoPseudoWeight x : ℚ) := by
              push_cast; linarith
            have hlt_n : 2 * w < twoPseudoWeight x := Nat.cast_lt.mp hlt_q
            have hle_q : (twoPseudoWeight x : ℚ) ≤ ((2 * w + 1 : ℕ) : ℚ) := by
              push_cast; linarith
            have hle_n : twoPseudoWeight x ≤ 2 * w + 1 := Nat.cast_le.mp hle_q
            have h2eq : twoPseudoWeight x = 2 * w + 1 := by omega
            have hq : ((twoPseudoWeight x : ℕ) : ℚ) = 2 * ((w : ℚ) + 1 / 2) := by
              rw [h2eq]; push_cast; ring
            linarith
          have hex0 : ∃ p : Fin n, coord x p = 0 := by
            by_contra hzf
            push Not at hzf
            have hev : Even (twoPseudoWeight x) := by
              rw [twoPseudoWeight_def]
              refine Finset.even_sum _ fun i _ ↦ ?_
              simp only [twoPseudoSymbolWeight_def, hzf i, ↓reduceIte]
              exact even_two_mul _
            have h2x := two_mul_pseudoWeight x
            rcases hev with ⟨m, hm⟩
            have hnat : 2 * m = 2 * w + 1 := by
              have hq : ((2 * m : ℕ) : ℚ) = ((2 * w + 1 : ℕ) : ℚ) := by
                have h2m : twoPseudoWeight x = 2 * m := by omega
                have hcast : ((twoPseudoWeight x : ℕ) : ℚ) = ((2 * m : ℕ) : ℚ) := by
                  rw [h2m]
                push_cast at hcast ⊢; linarith
              exact Nat.cast_injective hq
            omega
          obtain ⟨p, hp0⟩ := hex0
          let x' := updateCoord x p (((k - 1) / 2 : ℕ) : ZMod k)
          have hx'_w : pseudoWeight x' = (w : ℚ) := by
            rw [pseudoWeight_replace_zero_half_minus hk hodd x p hp0, hx_w]; ring
          have hx'_lo : (n : ℚ) ≤ pseudoWeight x' := by
            rw [hx'_w]; exact_mod_cast hw_lo
          have hx'_hi : pseudoWeight x' ≤ (w : ℚ) := le_of_eq hx'_w
          exact ⟨x', ⟨hx'_lo, hx'_hi⟩,
            pseudoWeight_differ_one hn _ _ ⟨hx_lo, hx_hi⟩ ⟨hx'_lo, by linarith⟩ p
              (fun i hip ↦ by simp [x', hip]),
            pseudoWeight_differ_one hn _ _ ⟨hx'_lo, by linarith⟩ ⟨hx_lo, hx_hi⟩ p
              (fun i hip ↦ by simp [x', hip])⟩
      intro a b ha_lo ha_hi hb_lo hb_hi
      obtain ⟨a', ha'_in, ha_a', _⟩ := h_to_Pw a ha_lo ha_hi
      obtain ⟨b', hb'_in, _, hb'_b⟩ := h_to_Pw b hb_lo hb_hi
      have ha'_adj : Pw.Adj (tupleSrc hn a') (tupleDst hn a') :=
        (pseudoWeightSubgraph_adj_tupleSrc_tupleDst_iff hn _ _ a').mpr ha'_in
      have hb'_adj : Pw.Adj (tupleSrc hn b') (tupleDst hn b') :=
        (pseudoWeightSubgraph_adj_tupleSrc_tupleDst_iff hn _ _ b').mpr hb'_in
      have ha'b' : EdgeReachable P hn a' b' :=
        EdgeReachable.mono hPw_le (edgeReachable_of_isStronglyConnected hsc_w ha'_adj hb'_adj)
      exact (ha_a'.trans (hPw_le.2 ha'_adj) ha'b').trans (hPw_le.2 hb'_adj) hb'_b
    · obtain ⟨ck, rfl⟩ := hodd
      have hk1 : 1 ≤ ck := by omega
      let s₀ : ℕ := cn * (2 * ck + 1) + ck
      have hs_eq : s = (s₀ : ℚ) := by
        dsimp [s, s₀]
        rw [hcn]
        split_ifs with h
        · push_cast; ring
        · exact False.elim (h ⟨ck, rfl⟩)
      have hs₀_lo : n < s₀ := by
        dsimp [s₀]; rw [hcn]; nlinarith
      have hs₀_hi : s₀ ≤ (2 * ck + 1 - 1) * n := by
        dsimp [s₀]; rw [hcn]; nlinarith
      rw [hs_eq]
      exact corollary_P_characteristic hk hn le_rfl hs₀_lo hs₀_hi

/-- Joint non-vacuity witness for `lemma_old_P_lemma` on the non-degenerate parameters
`(k, n) = (3, 2)`: all standing hypotheses hold and $P_3^{2, 5/2}(1)$ is Eulerian. -/
theorem witness_lemma_old_P_lemma :
    let k : ℕ := 3
    let n : ℕ := 2
    let s : ℚ := if Odd k then ((n : ℚ) * (k : ℚ) - 1) / 2 else ((n : ℚ) * (k : ℚ) - 2) / 2
    NeZero k ∧ 3 ≤ k ∧ 2 ≤ n ∧ s = 5 / 2 ∧
      IsEulerianSubgraph (pseudoWeightSubgraph (k := k) (by decide : 2 ≤ n) n s) := by
  intro k n s
  refine ⟨inferInstance, by decide, by decide, ?_, ?_⟩
  · have hodd : Odd (3 : ℕ) := by decide
    simp [s, k, n, hodd]; norm_num
  · exact lemma_old_P_lemma (k := 3) (n := 2) (by decide) (by decide)

/-- Application of Corollary 5.9: for $n \ge 2$, $k \ge 3$, and integers $r, s$ with
$n \le r < s \le (k - 1)n$, there exists a periodic cut-down de Bruijn sequence whose
$n$-tuples are precisely those $k$-ary $n$-tuples with pseudoweight in $[r, s]$. -/
theorem exists_pseudoWeight_cutDownDeBruijnSeq {k n r s : ℕ} [NeZero k] (hk : 3 ≤ k)
    (hn : 2 ≤ n) (hr_lo : n ≤ r) (hrs : r < s) (hs_hi : s ≤ (k - 1) * n) :
    ∃ (m : ℕ) (seq : ℕ → ZMod k),
      1 ≤ m ∧ IsCutDownDeBruijnSeq k n m seq ∧
      ∀ a : KTuple k n,
        (∃ i < m, windowTuple n seq i = a) ↔ (r : ℚ) ≤ pseudoWeight a ∧ pseudoWeight a ≤ s := by
  obtain ⟨c, hc⟩ := exists_tuple_pseudoWeight_nat hk hn hr_lo (by omega)
  obtain ⟨m, seq, hm, hseq, hmem⟩ := exists_cutDownDeBruijnSeq_of_isEulerian hn
    (pseudoWeightSubgraph hn r s) rfl (corollary_P_characteristic hk hn hr_lo hrs hs_hi)
    ⟨c, (pseudoWeightSubgraph_adj_tupleSrc_tupleDst_iff hn r s c).mpr
      ⟨le_of_eq hc.symm, by linarith [show (r : ℚ) ≤ (s : ℚ) by exact_mod_cast hrs.le]⟩⟩
  refine ⟨m, seq, hm, hseq, fun a ↦ ?_⟩
  rw [hmem a, pseudoWeightSubgraph_adj_tupleSrc_tupleDst_iff]

/-- Joint non-vacuity witness for `exists_pseudoWeight_cutDownDeBruijnSeq` and
`corollary_P_characteristic` on the non-degenerate parameters `(k, n, r, s) = (3, 2, 2, 3)`:
all standing and local hypotheses hold simultaneously and yield a periodic cut-down de Bruijn
sequence for $P_3^{2,3}(1)$. -/
theorem witness_pseudoWeight_cutDownDeBruijnSeq :
    let k : ℕ := 3
    let n : ℕ := 2
    let r : ℕ := 2
    let s : ℕ := 3
    NeZero k ∧ 3 ≤ k ∧ 2 ≤ n ∧ n ≤ r ∧ r < s ∧ s ≤ (k - 1) * n ∧
      ∃ (m : ℕ) (seq : ℕ → ZMod k),
        1 ≤ m ∧ IsCutDownDeBruijnSeq k n m seq ∧
        ∀ a : KTuple k n,
          (∃ i < m, windowTuple n seq i = a) ↔
            (r : ℚ) ≤ pseudoWeight a ∧ pseudoWeight a ≤ s := by
  intro k n r s
  refine ⟨inferInstance, by decide, by decide, by decide, by decide, by decide, ?_⟩
  exact exists_pseudoWeight_cutDownDeBruijnSeq (k := 3) (n := 2) (r := 2) (s := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide)

end Lemma5_7_And_Theorem5_8_And_Corollary5_9

end Papers.arxiv_2607_22350
