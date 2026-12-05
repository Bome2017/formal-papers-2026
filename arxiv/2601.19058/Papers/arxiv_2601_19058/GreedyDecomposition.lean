module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arantha Ranu, "Failure of the Gibbs
   inequality for continuous potentials", arXiv:2601.19058, https://arxiv.org/abs/2601.19058.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_19058.PotentialAndBounds

/-!
# Forbidden Word $\alpha\beta\alpha$ and Greedy Maximal $\mathcal{L}(Y)$-Decomposition

This module formalizes the combinatorial word-decomposition machinery used in the proofs of
Theorems `\label{exist}` and `\label{one}` in Section 5 of Arantha Ranu,
*Failure of the Gibbs inequality for continuous potentials* (`arXiv:2601.19058`):

1. **Forbidden word $\alpha\beta\alpha$ and subword closure of $\mathcal{L}(Y)$**:
   - `subword_mem_subshiftLanguage`, `mem_subshiftLanguage_one`,
   - `not_mem_subshiftLanguage_false_true_false`: $[\alpha, \beta, \alpha] \notin \mathcal{L}_3(Y)$.
2. **Greedy maximal $\mathcal{L}(Y)$-decomposition with sentinel $\alpha\beta\alpha$**:
   - `sentinelConfig`: extension of $W \in \mathcal{L}_n(Z)$ to $z_W \in [W]_Z$ with
     $(z_W)_n (z_W)_{n+1} (z_W)_{n+2} = \alpha\beta\alpha$,
   - `greedyMaxLen`, `greedyStart`, `greedyNumPieces`, `greedyPieceLen`, `greedyPieceWord`:
     maximal $\mathcal{L}(Y)$-segments $W_1, \dots, W_l$ of $W$ (`main.tex` lines 847–852).
3. **Orbit potential bound (`main.tex` Eq. 913)**:
   - `birkhoffSum_potentialPsi_sentinelConfig_le`:
     $$S_n\psi(z_W) \le \sum_{i=1}^l \left(S_{n_i}\psi_0(y_{W_i}) - 12\sqrt{n_i}\right) + 36.$$
4. **Unified partition-sum bound (`main.tex` Eqs. 937 & 1095)**:
   - `sum_exp_birkhoffSum_potentialPsi_sentinelConfig_le`: for any collection
     $S \subseteq \mathcal{L}_n(Z)$ whose greedy decompositions all have at least $L_{\min}$
     pieces,
     $$\sum_{W \in S} e^{S_n\psi(z_W)} \le
       2 e^{36} \left(\frac{1}{2}\right)^{L_{\min}} e^{-2\mu([\beta]_Z) n}.$$

## Main declarations

- `Papers.arxiv_2601_19058.subword_mem_subshiftLanguage`,
- `Papers.arxiv_2601_19058.not_mem_subshiftLanguage_false_true_false`,
- `Papers.arxiv_2601_19058.sentinelConfig`,
- `Papers.arxiv_2601_19058.greedyNumPieces`,
- `Papers.arxiv_2601_19058.birkhoffSum_potentialPsi_sentinelConfig_le`,
- `Papers.arxiv_2601_19058.sum_exp_birkhoffSum_potentialPsi_sentinelConfig_le`.

## Source correspondence

Corresponds to Section 5 (`main.tex` lines 843–938 and 1074–1096) of
`main.tex`.
-/

@[expose] public section

open Filter Finset Function MeasureTheory ProbabilityTheory Set SymbolicDynamics.FullShift
open scoped ENNReal Topology

namespace Papers.arxiv_2601_19058

/-! ### 1. Forbidden Word `αβα` and Subword Closure of `ℒ(Y)` -/

private lemma iterate_fullShiftMap_mem_subshiftY {y : FullShiftSpace}
    (hy : y ∈ subshiftY.carrier) (k : ℕ) :
    (fullShiftMap^[k]) y ∈ subshiftY.carrier := by
  induction k with
  | zero => exact hy
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact mapsTo_fullShiftMap_subshiftY ih

private lemma iterate_fullShiftMap_symm_mem_subshiftY {y : FullShiftSpace}
    (hy : y ∈ subshiftY.carrier) (k : ℕ) :
    (fullShiftMap.symm^[k]) y ∈ subshiftY.carrier := by
  induction k with
  | zero => exact hy
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact mapsTo_fullShiftMap_symm_subshiftY ih

theorem subword_mem_subshiftLanguage {M L a : ℕ} {W : Fin M → Bool}
    (hW : W ∈ subshiftLanguage M) (haL : a + L ≤ M) :
    (fun i : Fin L ↦ W ⟨a + i.1, by omega⟩) ∈ subshiftLanguage L := by
  rw [mem_subshiftLanguage_iff] at hW ⊢
  obtain ⟨y, hyY, hyW⟩ := hW
  refine ⟨(fullShiftMap^[a]) y, iterate_fullShiftMap_mem_subshiftY hyY a, fun i ↦ ?_⟩
  rw [fullShiftMap_iterate_apply]
  have hcast : (i.1 : ℤ) + (a : ℤ) = ((a + i.1 : ℕ) : ℤ) := by push_cast; ring
  rw [hcast]
  exact hyW ⟨a + i.1, by omega⟩

theorem mem_subshiftLanguage_one (b : Bool) :
    (fun _ : Fin 1 ↦ b) ∈ subshiftLanguage 1 := by
  rw [mem_subshiftLanguage_iff]
  cases b
  · let allOne : OdometerSpace := fun _ ↦ true
    have hbin_allOne : ∀ m : ℕ, PiNat.binaryPrefixVal m allOne = 2 ^ m - 1 := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        rw [PiNat.binaryPrefixVal_succ, ih]
        simp only [allOne, _root_.cond, one_mul, pow_succ]
        have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
        omega
    refine ⟨codingMap allOne, range_codingMap_subset_subshiftY ⟨allOne, rfl⟩, fun i ↦ ?_⟩
    have hi0 : i.1 = 0 := by omega
    rw [hi0, Nat.cast_zero, codingMap_apply, zpow_zero, codingBit_eq_false_iff]
    intro hA
    obtain ⟨m, hm5, hblock⟩ := Set.mem_iUnion₂.mp hA
    obtain ⟨j, hj, hcyl⟩ := mem_odometerBlock_iff.mp hblock
    have hmod := PiNat.binaryPrefixVal_odometer_iterate_mod m j ((odometerMap.symm^[j]) allOne)
    rw [odometerMap_iterate_symm_iterate] at hmod
    have h0 : PiNat.binaryPrefixVal m ((odometerMap.symm^[j]) allOne) = 0 := by
      rw [PiNat.binaryPrefixVal_def]
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hbit := mem_zeroCyl_iff.mp hcyl r (Finset.mem_range.mp hr)
      change (odometerMap.symm^[j]) allOne r = false at hbit
      rw [hbit]; simp
    rw [h0, zero_add, hbin_allOne] at hmod
    change (2 ^ m - 1) % 2 ^ m = j % 2 ^ m at hmod
    rw [Nat.mod_eq_of_lt (by omega : 2 ^ m - 1 < 2 ^ m),
      Nat.mod_eq_of_lt (lt_trans hj Nat.lt_two_pow_self)] at hmod
    have hm2 : m + 2 ≤ 2 ^ m := by
      have := Nat.lt_two_pow_self (n := m)
      omega
    omega
  · exact ⟨allBeta, allBeta_mem_subshiftY, fun _ ↦ rfl⟩

/-- The word $\alpha\beta\alpha$ (`[false, true, false]`) does not belong to $\mathcal{L}_3(Y)$
(`main.tex` line 845). -/
theorem not_mem_subshiftLanguage_false_true_false :
    (![false, true, false] : Fin 3 → Bool) ∉ subshiftLanguage 3 := by
  intro hmem
  rw [mem_subshiftLanguage_iff] at hmem
  obtain ⟨y, hyY, hyW⟩ := hmem
  have hy0 : y 0 = false := hyW 0
  have hy1 : y 1 = true := hyW 1
  have hy2 : y 2 = false := hyW 2
  rw [carrier_subshiftY, mem_closure_iff] at hyY
  obtain ⟨_, hcyl, x, rfl⟩ := hyY (symmCyl 3 y) (isClopen_symmCyl 3 y).isOpen
    (mem_symmCyl_iff.mpr fun _ _ ↦ rfl)
  have hx0 : x ∉ odometerTarget := by
    have h := hcyl 0 (by norm_num)
    rw [hy0, codingMap_apply, zpow_zero, codingBit_eq_false_iff] at h
    exact h
  have hx1 : odometerMap x ∈ odometerTarget := by
    have h := hcyl 1 (by norm_num)
    rw [hy1, codingMap_apply, zpow_one, codingBit_eq_true_iff] at h
    exact h
  have hx2 : (odometerMap^[2]) x ∉ odometerTarget := by
    have h := hcyl 2 (by norm_num)
    rw [hy2] at h
    change codingMap x ((2 : ℕ) : ℤ) = false at h
    rw [codingMap_apply_nat, codingBit_eq_false_iff] at h
    exact h
  obtain ⟨m, hm5, hblock⟩ := Set.mem_iUnion₂.mp hx1
  obtain ⟨j, hj, hcyl_m⟩ := mem_odometerBlock_iff.mp hblock
  by_cases hj0 : j = 0
  · subst hj0
    simp only [Function.iterate_zero, id_eq] at hcyl_m
    apply hx2
    refine Set.mem_iUnion₂.mpr ⟨m, hm5, mem_odometerBlock_iff.mpr ⟨1, by omega, ?_⟩⟩
    simpa [Function.iterate_succ_apply', Homeomorph.symm_apply_apply] using hcyl_m
  · apply hx0
    refine Set.mem_iUnion₂.mpr ⟨m, hm5, mem_odometerBlock_iff.mpr ⟨j - 1, by omega, ?_⟩⟩
    have hj_eq : j = (j - 1) + 1 := by omega
    have hstep : (odometerMap.symm^[j]) (odometerMap x) = (odometerMap.symm^[j - 1]) x := by
      conv_lhs => rw [hj_eq, Function.iterate_add_apply]
      simp [Homeomorph.symm_apply_apply]
    rwa [← hstep]

/-! ### 2. Greedy Maximal `ℒ(Y)`-Decomposition with Sentinel `αβα` -/

/-- Extension of an $n$-word $W$ to a configuration $z_W \in [W]_Z$ with sentinel
$(z_W)_n (z_W)_{n+1} (z_W)_{n+2} = \alpha\beta\alpha$. -/
def sentinelConfig {n : ℕ} (W : Fin n → Bool) : FullShiftSpace := fun i : ℤ ↦
  if h : 0 ≤ i ∧ i.toNat < n then W ⟨i.toNat, h.2⟩
  else if i = (n : ℤ) + 1 then true
  else false

theorem sentinelConfig_mem_wordCyl {n : ℕ} (W : Fin n → Bool) :
    sentinelConfig W ∈ wordCyl (List.ofFn W) := by
  intro i hi
  simp only [List.length_ofFn] at hi
  simp only [List.getElem_ofFn, sentinelConfig]
  have hcond : 0 ≤ (i : ℤ) ∧ (i : ℤ).toNat < n := ⟨by omega, by simpa using hi⟩
  rw [dite_eq_left_of_eq_true (eq_true hcond)]
  simp

private lemma subshiftLanguage_congr {A B : ℕ} (hAB : A = B) {W : Fin A → Bool} :
    W ∈ subshiftLanguage A ↔ (fun i : Fin B ↦ W ⟨i.1, hAB ▸ i.2⟩) ∈ subshiftLanguage B := by
  subst hAB
  rfl

private lemma sentinelConfig_not_mem_subshiftLanguage {n q : ℕ} (W : Fin n → Bool) (hq : q ≤ n) :
    (fun i : Fin (n + 3 - q) ↦ sentinelConfig W ((q + i.1 : ℕ) : ℤ)) ∉
      subshiftLanguage (n + 3 - q) := by
  intro hmem
  have hsub := subword_mem_subshiftLanguage (a := n - q) (L := 3) hmem (by omega)
  apply not_mem_subshiftLanguage_false_true_false
  convert hsub using 1
  ext i
  fin_cases i
  · simp only [sentinelConfig]
    have h1 : ¬(0 ≤ ((q + (n - q + 0) : ℕ) : ℤ) ∧
        ((q + (n - q + 0) : ℕ) : ℤ).toNat < n) := by omega
    rw [dite_eq_right_of_eq_false (eq_false h1)]
    split_ifs <;> [omega; rfl]
  · simp only [sentinelConfig]
    have h1 : ¬(0 ≤ ((q + (n - q + 1) : ℕ) : ℤ) ∧
        ((q + (n - q + 1) : ℕ) : ℤ).toNat < n) := by omega
    rw [dite_eq_right_of_eq_false (eq_false h1)]
    split_ifs <;> [rfl; omega]
  · simp only [sentinelConfig]
    have h1 : ¬(0 ≤ ((q + (n - q + 2) : ℕ) : ℤ) ∧
        ((q + (n - q + 2) : ℕ) : ℤ).toNat < n) := by omega
    rw [dite_eq_right_of_eq_false (eq_false h1)]
    split_ifs <;> [omega; rfl]

/-- The maximal length $n'_i \ge 1$ of a word in $\mathcal{L}(Y)$ starting at coordinate $q$ in
$z_W$ (`main.tex` line 847). -/
noncomputable def greedyMaxLen {n : ℕ} (W : Fin n → Bool) (q : ℕ) : ℕ := by
  classical
  exact if h : ∃ j : ℕ,
      (fun i : Fin (j + 1) ↦ sentinelConfig W ((q + i.1 : ℕ) : ℤ)) ∉
        subshiftLanguage (j + 1) then
    Nat.find h
  else 1

private lemma greedyMaxLen_spec {n q : ℕ} (W : Fin n → Bool) (hq : q ≤ n) :
    1 ≤ greedyMaxLen W q ∧
    q + greedyMaxLen W q ≤ n + 2 ∧
    (fun i : Fin (greedyMaxLen W q) ↦ sentinelConfig W ((q + i.1 : ℕ) : ℤ)) ∈
      subshiftLanguage (greedyMaxLen W q) ∧
    (fun i : Fin (greedyMaxLen W q + 1) ↦ sentinelConfig W ((q + i.1 : ℕ) : ℤ)) ∉
      subshiftLanguage (greedyMaxLen W q + 1) := by
  classical
  have hex : ∃ j : ℕ,
      (fun i : Fin (j + 1) ↦ sentinelConfig W ((q + i.1 : ℕ) : ℤ)) ∉
        subshiftLanguage (j + 1) := by
    refine ⟨n + 2 - q, ?_⟩
    have hlen : n + 2 - q + 1 = n + 3 - q := by omega
    have hnot := sentinelConfig_not_mem_subshiftLanguage W hq
    intro hmem
    exact hnot ((subshiftLanguage_congr hlen).mp hmem)
  have hdef : greedyMaxLen W q = Nat.find hex := by
    dsimp only [greedyMaxLen]
    rw [dite_eq_left_of_eq_true (eq_true hex)]
  rw [hdef]
  have hnot_find := Nat.find_spec hex
  have hne0 : Nat.find hex ≠ 0 := by
    intro h0
    rw [h0] at hnot_find
    apply hnot_find
    convert mem_subshiftLanguage_one (sentinelConfig W (q : ℤ)) using 1
    ext i
    simp
  have hle_n2 : Nat.find hex ≤ n + 2 - q := by
    refine Nat.find_min' hex ?_
    have hlen : n + 2 - q + 1 = n + 3 - q := by omega
    have hnot := sentinelConfig_not_mem_subshiftLanguage W hq
    intro hmem
    exact hnot ((subshiftLanguage_congr hlen).mp hmem)
  have hmem_prev :
      (fun i : Fin (Nat.find hex) ↦ sentinelConfig W ((q + i.1 : ℕ) : ℤ)) ∈
        subshiftLanguage (Nat.find hex) := by
    have hlt : Nat.find hex - 1 < Nat.find hex := by omega
    have hmin := Nat.find_min hex hlt
    push Not at hmin
    have hlen : Nat.find hex - 1 + 1 = Nat.find hex := by omega
    exact (subshiftLanguage_congr hlen).mp hmin
  exact ⟨by omega, by omega, hmem_prev, hnot_find⟩

/-- Cumulative start offsets $q'_k$ of the greedy maximal $\mathcal{L}(Y)$-decomposition of $W$. -/
noncomputable def greedyStart {n : ℕ} (W : Fin n → Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 => greedyStart W k + greedyMaxLen W (greedyStart W k)

@[simp]
theorem greedyStart_zero {n : ℕ} (W : Fin n → Bool) :
    greedyStart W 0 = 0 := rfl

@[simp]
theorem greedyStart_succ {n : ℕ} (W : Fin n → Bool) (k : ℕ) :
    greedyStart W (k + 1) = greedyStart W k + greedyMaxLen W (greedyStart W k) := rfl

theorem greedyStart_strictMono {n : ℕ} (W : Fin n → Bool) :
    StrictMono (greedyStart W) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  dsimp only [greedyStart]
  classical
  have hpos : 1 ≤ greedyMaxLen W (greedyStart W k) := by
    dsimp only [greedyMaxLen]
    split_ifs with hex
    · by_contra h0
      have hfind0 : Nat.find hex = 0 := by omega
      have hspec := Nat.find_spec hex
      rw [hfind0] at hspec
      apply hspec
      convert mem_subshiftLanguage_one (sentinelConfig W (greedyStart W k : ℤ)) using 1
      ext i
      simp
    · omega
  omega

theorem le_greedyStart {n : ℕ} (W : Fin n → Bool) (k : ℕ) :
    k ≤ greedyStart W k :=
  (greedyStart_strictMono W).id_le k

/-- Number of maximal $\mathcal{L}(Y)$-segments $l \ge 1$ in the greedy decomposition of $W$. -/
noncomputable def greedyNumPieces {n : ℕ} (W : Fin n → Bool) : ℕ := by
  classical
  have hex : ∃ k : ℕ, n ≤ greedyStart W k := ⟨n, le_greedyStart W n⟩
  exact Nat.find hex

theorem greedyNumPieces_spec {n : ℕ} (hn : 1 ≤ n) (W : Fin n → Bool) :
    1 ≤ greedyNumPieces W ∧
    greedyNumPieces W ≤ n ∧
    greedyStart W (greedyNumPieces W - 1) < n ∧
    n ≤ greedyStart W (greedyNumPieces W) := by
  classical
  have hex : ∃ k : ℕ, n ≤ greedyStart W k := ⟨n, le_greedyStart W n⟩
  have hdef : greedyNumPieces W = Nat.find hex := rfl
  rw [hdef]
  have hge : n ≤ greedyStart W (Nat.find hex) := Nat.find_spec hex
  have hne0 : Nat.find hex ≠ 0 := by
    intro h0
    rw [h0] at hge
    simp only [greedyStart] at hge
    omega
  have hle_n : Nat.find hex ≤ n := Nat.find_min' hex (le_greedyStart W n)
  have hprev : greedyStart W (Nat.find hex - 1) < n := by
    have hmin := Nat.find_min hex (by omega : Nat.find hex - 1 < Nat.find hex)
    exact not_le.mp hmin
  exact ⟨by omega, hle_n, hprev, hge⟩

/-- Lengths $n_1, \dots, n_l \ge 1$ of the maximal $\mathcal{L}(Y)$-pieces of $W$
(`main.tex` line 849). -/
noncomputable def greedyPieceLen {n : ℕ} (W : Fin n → Bool)
    (i : Fin (greedyNumPieces W)) : ℕ :=
  if i.1 + 1 < greedyNumPieces W then greedyMaxLen W (greedyStart W i.1)
  else n - greedyStart W i.1

theorem greedyPieceLen_def {n : ℕ} (W : Fin n → Bool) (i : Fin (greedyNumPieces W)) :
    greedyPieceLen W i =
      if i.1 + 1 < greedyNumPieces W then greedyMaxLen W (greedyStart W i.1)
      else n - greedyStart W i.1 := rfl

theorem greedyStart_lt_n_of_lt {n : ℕ} (hn : 1 ≤ n) (W : Fin n → Bool)
    {k : ℕ} (hk : k < greedyNumPieces W) :
    greedyStart W k < n := by
  obtain ⟨hl1, _, hprev, _⟩ := greedyNumPieces_spec hn W
  rcases eq_or_lt_of_le (by omega : k ≤ greedyNumPieces W - 1) with heq | hlt
  · rwa [heq]
  · exact lt_trans ((greedyStart_strictMono W) hlt) hprev

theorem greedyPieceLen_pos {n : ℕ} (hn : 1 ≤ n) (W : Fin n → Bool)
    (i : Fin (greedyNumPieces W)) :
    1 ≤ greedyPieceLen W i := by
  have hq_lt : greedyStart W i.1 < n := greedyStart_lt_n_of_lt hn W i.2
  dsimp only [greedyPieceLen]
  split_ifs with hlt
  · exact (greedyMaxLen_spec W (by omega : greedyStart W i.1 ≤ n)).1
  · omega

private lemma sum_greedyPieceLen_prefix {n : ℕ} (W : Fin n → Bool)
    {k : ℕ} (hk : k < greedyNumPieces W) :
    ∑ i ∈ Finset.range k,
      (if h : i < greedyNumPieces W then greedyPieceLen W ⟨i, h⟩ else 0) =
      greedyStart W k := by
  induction k with
  | zero => simp [greedyStart]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih (by omega), dite_eq_left_of_eq_true (eq_true (by omega))]
    dsimp only [greedyPieceLen, greedyStart]
    split_ifs; omega

theorem sum_greedyPieceLen_eq {n : ℕ} (hn : 1 ≤ n) (W : Fin n → Bool) :
    ∑ i : Fin (greedyNumPieces W), greedyPieceLen W i = n := by
  obtain ⟨hl1, _, _, _⟩ := greedyNumPieces_spec hn W
  have hsum_range : ∑ i : Fin (greedyNumPieces W), greedyPieceLen W i =
      ∑ i ∈ Finset.range (greedyNumPieces W),
        (if h : i < greedyNumPieces W then greedyPieceLen W ⟨i, h⟩ else 0) := by
    refine Finset.sum_bij (fun i _ ↦ i.1) (fun i _ ↦ Finset.mem_range.mpr i.2)
      (fun i₁ _ i₂ _ h ↦ Fin.ext h)
      (fun j hj ↦ ⟨⟨j, Finset.mem_range.mp hj⟩, Finset.mem_univ _, rfl⟩)
      (fun i _ ↦ by simp)
  rw [hsum_range]
  have hsplit : greedyNumPieces W = (greedyNumPieces W - 1) + 1 := by omega
  conv_lhs =>
    arg 1
    rw [hsplit]
  rw [Finset.sum_range_succ, sum_greedyPieceLen_prefix W (by omega),
    dite_eq_left_of_eq_true (eq_true (by omega))]
  dsimp only [greedyPieceLen]
  have := greedyStart_lt_n_of_lt hn W (by omega : greedyNumPieces W - 1 < greedyNumPieces W)
  split_ifs <;> omega

/-- The $i$-th maximal $\mathcal{L}(Y)$-subword $W_i \in \mathcal{L}_{n_i}(Y)$ of $W$. -/
noncomputable def greedyPieceWord {n : ℕ} (W : Fin n → Bool)
    (i : Fin (greedyNumPieces W)) : Fin (greedyPieceLen W i) → Bool := fun r ↦
  sentinelConfig W ((greedyStart W i.1 + r.1 : ℕ) : ℤ)

theorem greedyPieceWord_def {n : ℕ} (W : Fin n → Bool) (i : Fin (greedyNumPieces W))
    (r : Fin (greedyPieceLen W i)) :
    greedyPieceWord W i r = sentinelConfig W ((greedyStart W i.1 + r.1 : ℕ) : ℤ) := rfl

theorem greedyPieceWord_mem_subshiftLanguage {n : ℕ} (hn : 1 ≤ n) (W : Fin n → Bool)
    (i : Fin (greedyNumPieces W)) :
    greedyPieceWord W i ∈ subshiftLanguage (greedyPieceLen W i) := by
  obtain ⟨hl1, _, _, hge⟩ := greedyNumPieces_spec hn W
  have hq_lt : greedyStart W i.1 < n := greedyStart_lt_n_of_lt hn W i.2
  obtain ⟨_, _, hmem_max, _⟩ := greedyMaxLen_spec W (by omega : greedyStart W i.1 ≤ n)
  by_cases hlt : i.1 + 1 < greedyNumPieces W
  · have hlen : greedyPieceLen W i = greedyMaxLen W (greedyStart W i.1) := by
      dsimp only [greedyPieceLen]; split_ifs; rfl
    exact (subshiftLanguage_congr hlen).mpr hmem_max
  · have hle_max : n - greedyStart W i.1 ≤ greedyMaxLen W (greedyStart W i.1) := by
      have h1 : greedyStart W (greedyNumPieces W) =
          greedyStart W i.1 + greedyMaxLen W (greedyStart W i.1) := by
        have hstep : greedyNumPieces W = i.1 + 1 := by omega
        conv_lhs => rw [hstep, greedyStart]
      omega
    have hsub := subword_mem_subshiftLanguage (a := 0) (L := n - greedyStart W i.1)
      hmem_max (by omega)
    have hsub' : (fun r : Fin (n - greedyStart W i.1) ↦
        sentinelConfig W ((greedyStart W i.1 + r.1 : ℕ) : ℤ)) ∈
        subshiftLanguage (n - greedyStart W i.1) := by
      simpa [Nat.zero_add] using hsub
    have hlen : greedyPieceLen W i = n - greedyStart W i.1 := by
      dsimp only [greedyPieceLen]; split_ifs; rfl
    exact (subshiftLanguage_congr hlen).mpr hsub'

private lemma sigma_piece_eq {l₁ l₂ : ℕ} {c₁ : Fin l₁ → ℕ} {c₂ : Fin l₂ → ℕ}
    {w₁ : Π i : Fin l₁, {U : Fin (c₁ i) → Bool // U ∈ subshiftLanguage (c₁ i)}}
    {w₂ : Π i : Fin l₂, {U : Fin (c₂ i) → Bool // U ∈ subshiftLanguage (c₂ i)}}
    (heq : (⟨l₁, c₁, w₁⟩ : Σ (l : ℕ) (c : Fin l → ℕ),
        Π i : Fin l, {U : Fin (c i) → Bool // U ∈ subshiftLanguage (c i)}) =
      ⟨l₂, c₂, w₂⟩) :
    ∃ (hl : l₁ = l₂) (hc : ∀ j : Fin l₁, c₁ j = c₂ ⟨j.1, hl ▸ j.2⟩),
      ∀ (j : Fin l₁) (r : Fin (c₁ j)),
        (w₁ j).1 r = (w₂ ⟨j.1, hl ▸ j.2⟩).1 ⟨r.1, hc j ▸ r.2⟩ := by
  obtain ⟨rfl, hrest⟩ := Sigma.mk.inj_iff.mp heq
  obtain ⟨rfl, hw⟩ := Sigma.mk.inj_iff.mp (eq_of_heq hrest)
  refine ⟨rfl, fun _ ↦ rfl, fun j r ↦ ?_⟩
  have hj := congrArg Subtype.val (congrFun (eq_of_heq hw) j)
  exact congrFun hj r

private lemma injective_greedyDecomposition {n : ℕ} (hn : 1 ≤ n) :
    Function.Injective fun W : Fin n → Bool ↦
      (⟨greedyNumPieces W, greedyPieceLen W,
        fun i : Fin (greedyNumPieces W) ↦
          ⟨greedyPieceWord W i, greedyPieceWord_mem_subshiftLanguage hn W i⟩⟩ :
        Σ (l : ℕ) (c : Fin l → ℕ),
          Π i : Fin l, {U : Fin (c i) → Bool // U ∈ subshiftLanguage (c i)}) := by
  intro W₁ W₂ heq
  obtain ⟨hl_eq, hc_eq, hw_eq⟩ := sigma_piece_eq heq
  have hstart_eq : ∀ m < greedyNumPieces W₁,
      greedyStart W₁ m = greedyStart W₂ m := by
    intro m hm
    induction m with
    | zero => simp [greedyStart]
    | succ m ih =>
      have hlen_m := hc_eq ⟨m, by omega⟩
      dsimp only [greedyPieceLen] at hlen_m
      split_ifs at hlen_m
      · simp only [greedyStart]
        have ihm := ih (by omega)
        omega
      · omega
  ext t
  obtain ⟨hl1, _, _, _⟩ := greedyNumPieces_spec hn W₁
  have hex_gt : ∃ m : ℕ, t.1 < greedyStart W₁ m := ⟨t.1 + 1, by
    have := le_greedyStart W₁ (t.1 + 1); omega⟩
  let m := Nat.find hex_gt
  have hm_gt : t.1 < greedyStart W₁ m := Nat.find_spec hex_gt
  have hm_ne0 : m ≠ 0 := by intro h0; rw [h0] at hm_gt; simp [greedyStart] at hm_gt
  have hm_prev : greedyStart W₁ (m - 1) ≤ t.1 :=
    not_lt.mp (Nat.find_min hex_gt (by omega : m - 1 < m))
  have hm_le_l : m ≤ greedyNumPieces W₁ := by
    by_contra hgt
    have hge_l : greedyNumPieces W₁ ≤ m - 1 := by omega
    have h1 : n ≤ greedyStart W₁ (m - 1) :=
      le_trans (greedyNumPieces_spec hn W₁).2.2.2
        ((greedyStart_strictMono W₁).monotone hge_l)
    omega
  let i₁ : Fin (greedyNumPieces W₁) := ⟨m - 1, by omega⟩
  have ht_lt_end : t.1 < greedyStart W₁ i₁.1 + greedyPieceLen W₁ i₁ := by
    dsimp only [i₁, greedyPieceLen]
    split_ifs with hlt
    · have hstep : greedyStart W₁ m =
          greedyStart W₁ (m - 1) + greedyMaxLen W₁ (greedyStart W₁ (m - 1)) := by
        have hm_eq : m = (m - 1) + 1 := by omega
        conv_lhs => rw [hm_eq, greedyStart]
      omega
    · omega
  let r₁ : Fin (greedyPieceLen W₁ i₁) := ⟨t.1 - greedyStart W₁ i₁.1, by
    dsimp only [i₁] at ht_lt_end ⊢; omega⟩
  have hw_piece := hw_eq i₁ r₁
  dsimp only [greedyPieceWord, sentinelConfig] at hw_piece
  have hidx1 : ((greedyStart W₁ i₁.1 + r₁.1 : ℕ) : ℤ) = (t.1 : ℤ) := by
    dsimp only [r₁, i₁] at ht_lt_end ⊢; omega
  have hidx2 : ((greedyStart W₂ i₁.1 + r₁.1 : ℕ) : ℤ) = (t.1 : ℤ) := by
    rw [← hstart_eq i₁.1 i₁.2]; exact hidx1
  rw [hidx1, hidx2] at hw_piece
  have hcond : 0 ≤ (t.1 : ℤ) ∧ (t.1 : ℤ).toNat < n := ⟨by omega, t.2⟩
  rw [dite_eq_left_of_eq_true (eq_true hcond), dite_eq_left_of_eq_true (eq_true hcond)] at hw_piece
  exact hw_piece

/-! ### 3. Orbit Potential Bound along Greedy Decompositions (`main.tex` Eq. 913) -/

private lemma birkhoffSum_shift_split {ψ : FullShiftSpace → ℝ} (z : FullShiftSpace) (a b : ℕ) :
    birkhoffSum fullShiftMap ψ (a + b) z =
      birkhoffSum fullShiftMap ψ a z + birkhoffSum fullShiftMap ψ b ((fullShiftMap^[a]) z) := by
  induction b with
  | zero => simp [birkhoffSum]
  | succ b ih =>
    rw [← Nat.add_assoc, birkhoffSum_succ, birkhoffSum_succ]
    simp only [Pi.add_apply, Function.comp_apply]
    rw [ih, add_comm a b, Function.iterate_add_apply]
    ring

private lemma birkhoffSum_prefix_eq_greedyStart {n : ℕ} (W : Fin n → Bool)
    {k : ℕ} (hk : k < greedyNumPieces W) :
    birkhoffSum fullShiftMap potentialPsi (greedyStart W k) (sentinelConfig W) =
      ∑ i ∈ Finset.range k,
        if h : i < greedyNumPieces W then
          birkhoffSum fullShiftMap potentialPsi (greedyPieceLen W ⟨i, h⟩)
            ((fullShiftMap^[greedyStart W i]) (sentinelConfig W))
        else 0 := by
  induction k with
  | zero => simp [greedyStart, birkhoffSum]
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih (by omega), dite_eq_left_of_eq_true (eq_true (by omega))]
    dsimp only [greedyStart, greedyPieceLen]
    split_ifs
    exact birkhoffSum_shift_split (sentinelConfig W) (greedyStart W k)
      (greedyMaxLen W (greedyStart W k))

private lemma birkhoffSum_potentialPsi_sentinelConfig_split {n : ℕ} (hn : 1 ≤ n)
    (W : Fin n → Bool) :
    birkhoffSum fullShiftMap potentialPsi n (sentinelConfig W) =
      ∑ i : Fin (greedyNumPieces W),
        birkhoffSum fullShiftMap potentialPsi (greedyPieceLen W i)
          ((fullShiftMap^[greedyStart W i.1]) (sentinelConfig W)) := by
  obtain ⟨hl1, _, _, _⟩ := greedyNumPieces_spec hn W
  have hsum_range :
      (∑ i : Fin (greedyNumPieces W),
        birkhoffSum fullShiftMap potentialPsi (greedyPieceLen W i)
          ((fullShiftMap^[greedyStart W i.1]) (sentinelConfig W))) =
      ∑ i ∈ Finset.range (greedyNumPieces W),
        if h : i < greedyNumPieces W then
          birkhoffSum fullShiftMap potentialPsi (greedyPieceLen W ⟨i, h⟩)
            ((fullShiftMap^[greedyStart W i]) (sentinelConfig W))
        else 0 := by
    refine Finset.sum_bij (fun i _ ↦ i.1) (fun i _ ↦ Finset.mem_range.mpr i.2)
      (fun i₁ _ i₂ _ h ↦ Fin.ext h)
      (fun j hj ↦ ⟨⟨j, Finset.mem_range.mp hj⟩, Finset.mem_univ _, rfl⟩)
      (fun i _ ↦ by simp)
  rw [hsum_range]
  have hsplit : greedyNumPieces W = (greedyNumPieces W - 1) + 1 := by omega
  conv_rhs =>
    arg 1
    rw [hsplit]
  rw [Finset.sum_range_succ, ← birkhoffSum_prefix_eq_greedyStart W (by omega),
    dite_eq_left_of_eq_true (eq_true (by omega))]
  have hq_lt := greedyStart_lt_n_of_lt hn W (by omega : greedyNumPieces W - 1 < greedyNumPieces W)
  have hn_eq : n = greedyStart W (greedyNumPieces W - 1) +
      greedyPieceLen W ⟨greedyNumPieces W - 1, by omega⟩ := by
    dsimp only [greedyPieceLen]
    split_ifs <;> omega
  have hlhs :
      birkhoffSum fullShiftMap potentialPsi n (sentinelConfig W) =
        birkhoffSum fullShiftMap potentialPsi
          (greedyStart W (greedyNumPieces W - 1) +
            greedyPieceLen W ⟨greedyNumPieces W - 1, by omega⟩)
          (sentinelConfig W) :=
    congrArg (fun k ↦ birkhoffSum fullShiftMap potentialPsi k (sentinelConfig W)) hn_eq
  rw [hlhs]
  exact birkhoffSum_shift_split (sentinelConfig W) (greedyStart W (greedyNumPieces W - 1)) _

private lemma birkhoffSum_potentialPsi_piece_le {n : ℕ} (hn : 1 ≤ n) (W : Fin n → Bool)
    (i : Fin (greedyNumPieces W)) {y : FullShiftSpace}
    (hy : y ∈ wordCyl (List.ofFn (greedyPieceWord W i))) :
    birkhoffSum fullShiftMap potentialPsi (greedyPieceLen W i)
        ((fullShiftMap^[greedyStart W i.1]) (sentinelConfig W)) ≤
      birkhoffSum fullShiftMap potentialPsi0 (greedyPieceLen W i) y -
        12 * Real.sqrt (greedyPieceLen W i : ℝ) +
          if i.1 + 1 < greedyNumPieces W then 0 else 36 := by
  have hq_lt : greedyStart W i.1 < n := greedyStart_lt_n_of_lt hn W i.2
  obtain ⟨hmax1, _, _, hnot_max1⟩ := greedyMaxLen_spec W (by omega : greedyStart W i.1 ≤ n)
  let q := greedyStart W i.1
  let d := greedyPieceLen W i
  let m := greedyMaxLen W q
  have hd_pos : 1 ≤ d := greedyPieceLen_pos hn W i
  have hd_le_m : d ≤ m := by
    dsimp only [d, greedyPieceLen, m, q]
    split_ifs with hlt
    · exact le_rfl
    · obtain ⟨_, _, _, hge⟩ := greedyNumPieces_spec hn W
      have hstep : greedyNumPieces W = i.1 + 1 := by omega
      have hq_end : greedyStart W (greedyNumPieces W) =
          greedyStart W i.1 + greedyMaxLen W (greedyStart W i.1) := by
        conv_lhs => rw [hstep, greedyStart]
      omega
  have hm_le_d2 : m ≤ d + 2 := by
    dsimp only [d, greedyPieceLen, m, q]
    split_ifs with hlt
    · omega
    · obtain ⟨_, hmax_n2, _, _⟩ := greedyMaxLen_spec W (by omega : greedyStart W i.1 ≤ n)
      omega
  have hpsi0_eq :
      birkhoffSum fullShiftMap potentialPsi0 d ((fullShiftMap^[q]) (sentinelConfig W)) =
        birkhoffSum fullShiftMap potentialPsi0 d y := by
    have hsum_fn : ∀ (k : ℕ) (z : FullShiftSpace),
        birkhoffSum fullShiftMap potentialPsi0 k z =
          ∑ r ∈ Finset.range k, potentialPsi0 ((fullShiftMap^[r]) z) := by
      intro k z; induction k with
      | zero => simp [birkhoffSum]
      | succ k ihk =>
        rw [birkhoffSum_succ, Finset.sum_range_succ]
        simp only [Pi.add_apply, Function.comp_apply]
        rw [ihk]
    rw [hsum_fn, hsum_fn]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr_lt : r < d := Finset.mem_range.mp hr
    have hy_r := hy r (by simp only [List.length_ofFn]; exact hr_lt)
    simp only [List.getElem_ofFn, greedyPieceWord] at hy_r
    simp only [potentialPsi0_def, fullShiftMap_iterate_apply, zero_add]
    have hcast : ((q + r : ℕ) : ℤ) = (r : ℤ) + (q : ℤ) := by push_cast; ring
    rw [← hcast, hy_r]
  have hpsi1_each : ∀ r < d,
      potentialPsi1 ((fullShiftMap^[r]) ((fullShiftMap^[q]) (sentinelConfig W))) ≤
        -12 / Real.sqrt (m : ℝ) := by
    intro r hr
    let zr := (fullShiftMap^[r]) ((fullShiftMap^[q]) (sentinelConfig W))
    have hno_y : ¬∃ wY ∈ subshiftY.carrier, ∀ s : ℤ, |s| < ((m + 1 : ℕ) : ℤ) → wY s = zr s := by
      rintro ⟨wY, hwY, hw_eq⟩
      apply hnot_max1
      rw [mem_subshiftLanguage_iff]
      refine ⟨(fullShiftMap.symm^[r]) wY, iterate_fullShiftMap_symm_mem_subshiftY hwY r, fun t ↦ ?_⟩
      rw [fullShiftMap_symm_iterate_apply]
      have hm_eq : m = greedyMaxLen W (greedyStart W i.1) := rfl
      have hr_lt_m : r < m := lt_of_lt_of_le hr hd_le_m
      have habs : |(t.1 : ℤ) - (r : ℤ)| < ((m + 1 : ℕ) : ℤ) := by
        rw [abs_lt]; omega
      rw [hw_eq ((t.1 : ℤ) - (r : ℤ)) habs]
      simp only [zr, fullShiftMap_iterate_apply, q]
      congr 1; omega
    have hdist_le : distIndexSubshiftY zr ≤ m + 1 := by
      classical
      have hex : ∃ k : ℕ, ¬∃ wY ∈ subshiftY.carrier, ∀ s : ℤ, |s| < (k : ℤ) → wY s = zr s :=
        ⟨m + 1, hno_y⟩
      rw [distIndexSubshiftY_def]
      rw [dite_eq_left_of_eq_true (eq_true hex)]
      exact Nat.find_min' hex hno_y
    have hzr_not : zr ∉ subshiftY.carrier := fun hzY ↦
      hno_y ⟨zr, hzY, fun _ _ ↦ rfl⟩
    have hk2 := two_le_distIndexSubshiftY_of_not_mem hzr_not
    have hsub_pos : (0 : ℝ) < ((distIndexSubshiftY zr - 1 : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (by omega)
    have hsqrt_pos : 0 < Real.sqrt ((distIndexSubshiftY zr - 1 : ℕ) : ℝ) :=
      Real.sqrt_pos.mpr hsub_pos
    have hsqrt_le : Real.sqrt ((distIndexSubshiftY zr - 1 : ℕ) : ℝ) ≤ Real.sqrt (m : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast (by omega : distIndexSubshiftY zr - 1 ≤ m))
    change potentialPsi1 zr ≤ -12 / Real.sqrt (m : ℝ)
    rw [potentialPsi1_def]
    by_cases hmem : zr ∈ subshiftY.carrier
    · exact False.elim (hzr_not hmem)
    · simp only [hmem, ↓reduceIte]
      rw [div_le_div_iff₀ hsqrt_pos (lt_of_lt_of_le hsqrt_pos hsqrt_le)]
      nlinarith
  have hsplit_psi :
      birkhoffSum fullShiftMap potentialPsi d ((fullShiftMap^[q]) (sentinelConfig W)) =
        birkhoffSum fullShiftMap potentialPsi0 d ((fullShiftMap^[q]) (sentinelConfig W)) +
          birkhoffSum fullShiftMap potentialPsi1 d ((fullShiftMap^[q]) (sentinelConfig W)) := by
    induction d with
    | zero => simp [birkhoffSum]
    | succ d' ihd =>
      rw [birkhoffSum_succ, birkhoffSum_succ, birkhoffSum_succ]
      simp only [Pi.add_apply, Function.comp_apply, potentialPsi_def]
      rw [ihd]
      ring
  have hsum_psi1 :
      birkhoffSum fullShiftMap potentialPsi1 d ((fullShiftMap^[q]) (sentinelConfig W)) ≤
        -12 * (d : ℝ) / Real.sqrt (m : ℝ) := by
    have hsum_fn :
        birkhoffSum fullShiftMap potentialPsi1 d ((fullShiftMap^[q]) (sentinelConfig W)) =
          ∑ r ∈ Finset.range d,
            potentialPsi1 ((fullShiftMap^[r]) ((fullShiftMap^[q]) (sentinelConfig W))) := by
      induction d with
      | zero => simp [birkhoffSum]
      | succ d' ihd =>
        rw [birkhoffSum_succ, Finset.sum_range_succ]
        simp only [Pi.add_apply, Function.comp_apply]
        rw [ihd]
    rw [hsum_fn]
    calc ∑ r ∈ Finset.range d,
            potentialPsi1 ((fullShiftMap^[r]) ((fullShiftMap^[q]) (sentinelConfig W)))
        ≤ ∑ _ ∈ Finset.range d, (-12 / Real.sqrt (m : ℝ)) :=
          Finset.sum_le_sum fun r hr ↦ hpsi1_each r (Finset.mem_range.mp hr)
      _ = (d : ℝ) * (-12 / Real.sqrt (m : ℝ)) := by
          rw [Finset.sum_const, Finset.card_range, _root_.nsmul_eq_mul]
      _ = -12 * (d : ℝ) / Real.sqrt (m : ℝ) := by ring
  rw [hsplit_psi, hpsi0_eq]
  have hd_r : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  have hm_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_d_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_r
  have hsqrt_m_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_r
  split_ifs with hlt
  · have hm_eq_d : m = d := by
      dsimp only [d, greedyPieceLen, m, q]
      split_ifs
      rfl
    have hsq_eq : (d : ℝ) / Real.sqrt (d : ℝ) = Real.sqrt (d : ℝ) :=
      Real.div_sqrt
    have hdiv_rew : -12 * (d : ℝ) / Real.sqrt (m : ℝ) = -12 * ((d : ℝ) / Real.sqrt (d : ℝ)) := by
      rw [hm_eq_d]; ring
    linarith
  · have hsqrt_d_le_m : Real.sqrt (d : ℝ) ≤ Real.sqrt (m : ℝ) :=
      Real.sqrt_le_sqrt (Nat.cast_le.mpr hd_le_m)
    have hdiff_sqrt : Real.sqrt (m : ℝ) - Real.sqrt (d : ℝ) ≤ 2 := by
      have hsq_diff : Real.sqrt (m : ℝ) ^ 2 - Real.sqrt (d : ℝ) ^ 2 ≤ 2 := by
        rw [Real.sq_sqrt hm_r.le, Real.sq_sqrt hd_r.le]
        have : (m : ℝ) ≤ (d : ℝ) + 2 := by exact_mod_cast hm_le_d2
        linarith
      have hsum_ge1 : 1 ≤ Real.sqrt (m : ℝ) + Real.sqrt (d : ℝ) := by
        have : 1 ≤ Real.sqrt (d : ℝ) := by
          rw [← Real.sqrt_one]
          exact Real.sqrt_le_sqrt (by exact_mod_cast hd_pos)
        linarith
      nlinarith
    have hlast_bound : -12 * (d : ℝ) / Real.sqrt (m : ℝ) ≤ -12 * Real.sqrt (d : ℝ) + 36 := by
      rw [div_le_iff₀ hsqrt_m_pos]
      have hsq_d : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) :=
        Real.mul_self_sqrt hd_r.le
      nlinarith
    linarith

/-- Total orbit bound (`main.tex` Eq. 913): for every $n \ge 1$ and $W \in \mathcal{L}_n(Z)$,
$$S_n\psi(z_W) \le \sum_{i=1}^l \left(S_{n_i}\psi_0(y_{W_i}) - 12\sqrt{n_i}\right) + 36.$$ -/
theorem birkhoffSum_potentialPsi_sentinelConfig_le {n : ℕ} (hn : 1 ≤ n) (W : Fin n → Bool)
    (y_of : ∀ m : ℕ, (Fin m → Bool) → FullShiftSpace)
    (hy_cyl : ∀ m U, U ∈ subshiftLanguage m → y_of m U ∈ wordCyl (List.ofFn U)) :
    birkhoffSum fullShiftMap potentialPsi n (sentinelConfig W) ≤
      (∑ i : Fin (greedyNumPieces W),
        (birkhoffSum fullShiftMap potentialPsi0 (greedyPieceLen W i)
            (y_of (greedyPieceLen W i) (greedyPieceWord W i)) -
          12 * Real.sqrt (greedyPieceLen W i : ℝ))) + 36 := by
  rw [birkhoffSum_potentialPsi_sentinelConfig_split hn W]
  calc ∑ i : Fin (greedyNumPieces W),
        birkhoffSum fullShiftMap potentialPsi (greedyPieceLen W i)
          ((fullShiftMap^[greedyStart W i.1]) (sentinelConfig W))
      ≤ ∑ i : Fin (greedyNumPieces W),
          (birkhoffSum fullShiftMap potentialPsi0 (greedyPieceLen W i)
              (y_of (greedyPieceLen W i) (greedyPieceWord W i)) -
            12 * Real.sqrt (greedyPieceLen W i : ℝ) +
              if i.1 + 1 < greedyNumPieces W then 0 else 36) :=
        Finset.sum_le_sum fun i _ ↦ birkhoffSum_potentialPsi_piece_le hn W i
          (hy_cyl _ _ (greedyPieceWord_mem_subshiftLanguage hn W i))
    _ = (∑ i : Fin (greedyNumPieces W),
          (birkhoffSum fullShiftMap potentialPsi0 (greedyPieceLen W i)
              (y_of (greedyPieceLen W i) (greedyPieceWord W i)) -
            12 * Real.sqrt (greedyPieceLen W i : ℝ))) +
          ∑ i : Fin (greedyNumPieces W), if i.1 + 1 < greedyNumPieces W then 0 else 36 :=
        Finset.sum_add_distrib
    _ = (∑ i : Fin (greedyNumPieces W),
          (birkhoffSum fullShiftMap potentialPsi0 (greedyPieceLen W i)
              (y_of (greedyPieceLen W i) (greedyPieceWord W i)) -
            12 * Real.sqrt (greedyPieceLen W i : ℝ))) + 36 := by
        congr 1
        obtain ⟨hl1, _, _, _⟩ := greedyNumPieces_spec hn W
        rw [Finset.sum_eq_single ⟨greedyNumPieces W - 1, by omega⟩]
        · dsimp only
          split_ifs
          · omega
          · rfl
        · intro i _ hne
          have hlt : i.1 + 1 < greedyNumPieces W := by
            have : i.1 ≠ greedyNumPieces W - 1 := fun h ↦ hne (Fin.ext h)
            omega
          split_ifs
          rfl
        · intro hnot; exact False.elim (hnot (Finset.mem_univ _))

/-! ### 4. Unified Partition-Sum Bound over Greedy Piece Counts (`main.tex` Eqs. 937 & 1095) -/

private lemma exists_codingRepOfWord {m : ℕ} {U : Fin m → Bool}
    (hU : U ∈ subshiftLanguage m) :
    ∃ y : FullShiftSpace,
      y ∈ wordCyl (List.ofFn U) ∧ y ∈ Set.range codingMap := by
  obtain ⟨yY, hyY, hyU⟩ := mem_subshiftLanguage_iff.mp hU
  rw [carrier_subshiftY, mem_closure_iff] at hyY
  exact hyY (wordCyl (List.ofFn U)) (isClopen_wordCyl _).isOpen
    (fun i hi ↦ by simp only [List.length_ofFn] at hi; simp [hyU ⟨i, hi⟩])

private noncomputable def codingRepOfWord (m : ℕ) (U : Fin m → Bool) : FullShiftSpace := by
  classical
  exact if hU : U ∈ subshiftLanguage m then (exists_codingRepOfWord hU).choose else allBeta

private lemma codingRepOfWord_spec {m : ℕ} {U : Fin m → Bool} (hU : U ∈ subshiftLanguage m) :
    codingRepOfWord m U ∈ Set.range codingMap ∧
      codingRepOfWord m U ∈ wordCyl (List.ofFn U) := by
  classical
  dsimp only [codingRepOfWord]
  rw [dite_eq_left_of_eq_true (eq_true hU)]
  obtain ⟨h1, h2⟩ := (exists_codingRepOfWord hU).choose_spec
  exact ⟨h2, h1⟩

private lemma sigma_icc_piece_eq {n : ℕ} {S : Finset ℕ}
    {l₁ l₂ : S} {c₁ : Fin l₁.1 → Fin (n + 1)} {c₂ : Fin l₂.1 → Fin (n + 1)}
    {w₁ : Π i : Fin l₁.1, subshiftLanguage (c₁ i).1}
    {w₂ : Π i : Fin l₂.1, subshiftLanguage (c₂ i).1}
    (heq : (⟨l₁, c₁, w₁⟩ : Σ (l : S) (c : Fin l.1 → Fin (n + 1)),
        Π i : Fin l.1, subshiftLanguage (c i).1) = ⟨l₂, c₂, w₂⟩) :
    (⟨l₁.1, fun i ↦ (c₁ i).1, fun i ↦ ⟨(w₁ i).1, (w₁ i).2⟩⟩ :
      Σ (l : ℕ) (c : Fin l → ℕ),
        Π i : Fin l, {U : Fin (c i) → Bool // U ∈ subshiftLanguage (c i)}) =
    ⟨l₂.1, fun i ↦ (c₂ i).1, fun i ↦ ⟨(w₂ i).1, (w₂ i).2⟩⟩ := by
  obtain ⟨hl_eq, hrest⟩ := Sigma.mk.inj_iff.mp heq
  subst hl_eq
  obtain ⟨hc_eq, hw_heq⟩ := Sigma.mk.inj_iff.mp (eq_of_heq hrest)
  subst hc_eq
  obtain rfl := eq_of_heq hw_heq
  rfl

/-- Unified exponential bound (`main.tex` Eqs. 937 & 1095): for any $n \ge 1$,
$L_{\min} \in \mathbb{N}$, and any subset $S \subseteq \mathcal{L}_n(Z)$ of words whose greedy
maximal $\mathcal{L}(Y)$-decomposition has at least $L_{\min}$ pieces,
$$\sum_{W \in S} e^{S_n\psi(z_W)} \le
  2 e^{36} \left(\frac{1}{2}\right)^{L_{\min}} e^{-2\mu([\beta]_Z) n}.$$ -/
theorem sum_exp_birkhoffSum_potentialPsi_sentinelConfig_le {n L_min : ℕ}
    (hn : 1 ≤ n) (S : Finset (Fin n → Bool))
    (hS_pieces : ∀ W ∈ S, L_min ≤ greedyNumPieces W) :
    ∑ W ∈ S, Real.exp (birkhoffSum fullShiftMap potentialPsi n (sentinelConfig W)) ≤
      2 * Real.exp 36 * ((1 : ℝ) / 2) ^ L_min *
        Real.exp (-2 * pushforwardMeasure.real (wordCyl [true]) * (n : ℝ)) := by
  classical
  let pieceWeight : ∀ m : ℕ, (Fin m → Bool) → ℝ := fun m U ↦
    Real.exp (birkhoffSum fullShiftMap potentialPsi0 m (codingRepOfWord m U) -
      12 * Real.sqrt (m : ℝ))
  have hpiece_nonneg : ∀ m U, 0 ≤ pieceWeight m U := fun _ _ ↦ (Real.exp_pos _).le
  have hW_bound : ∀ W ∈ S,
      Real.exp (birkhoffSum fullShiftMap potentialPsi n (sentinelConfig W)) ≤
        Real.exp 36 * ∏ i : Fin (greedyNumPieces W),
          pieceWeight (greedyPieceLen W i) (greedyPieceWord W i) := by
    intro W _
    have hlin := birkhoffSum_potentialPsi_sentinelConfig_le hn W codingRepOfWord
      (fun _ _ hU ↦ (codingRepOfWord_spec hU).2)
    calc Real.exp (birkhoffSum fullShiftMap potentialPsi n (sentinelConfig W))
        ≤ Real.exp ((∑ i : Fin (greedyNumPieces W),
              (birkhoffSum fullShiftMap potentialPsi0 (greedyPieceLen W i)
                  (codingRepOfWord (greedyPieceLen W i) (greedyPieceWord W i)) -
                12 * Real.sqrt (greedyPieceLen W i : ℝ))) + 36) :=
          Real.exp_le_exp.mpr hlin
      _ = Real.exp 36 * ∏ i : Fin (greedyNumPieces W),
            pieceWeight (greedyPieceLen W i) (greedyPieceWord W i) := by
          rw [Real.exp_add, Real.exp_sum, mul_comm]
  let DecompSigma := Σ (l : Finset.Icc L_min n)
    (c : Fin l.1 → Fin (n + 1)),
    Π i : Fin l.1, subshiftLanguage (c i).1
  let isValidComp : ∀ (l : ℕ), (Fin l → Fin (n + 1)) → Prop := fun l c ↦
    (∀ i : Fin l, 1 ≤ (c i).1) ∧ ∑ i : Fin l, (c i).1 = n
  let toDecomp : ∀ W ∈ S, DecompSigma := fun W hW ↦
    let spec := greedyNumPieces_spec hn W
    let l : Finset.Icc L_min n := ⟨greedyNumPieces W,
      Finset.mem_Icc.mpr ⟨hS_pieces W hW, spec.2.1⟩⟩
    let c : Fin l.1 → Fin (n + 1) := fun i ↦
      ⟨greedyPieceLen W i, Nat.lt_succ_of_le (by
        have hle := Finset.single_le_sum (f := greedyPieceLen W) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ i)
        linarith [sum_greedyPieceLen_eq hn W])⟩
    ⟨l, c, fun i ↦ ⟨greedyPieceWord W i, greedyPieceWord_mem_subshiftLanguage hn W i⟩⟩
  let sigmaWeight : DecompSigma → ℝ := fun d ↦
    if isValidComp d.1.1 d.2.1 then
      ∏ i : Fin d.1.1, pieceWeight (d.2.1 i).1 (d.2.2 i).1
    else 0
  have htoDecomp_valid : ∀ W (hW : W ∈ S), isValidComp (toDecomp W hW).1.1 (toDecomp W hW).2.1 :=
    fun W _ ↦ ⟨fun i ↦ greedyPieceLen_pos hn W i, sum_greedyPieceLen_eq hn W⟩
  have htoDecomp_inj : ∀ W₁ (hW₁ : W₁ ∈ S) W₂ (hW₂ : W₂ ∈ S),
      toDecomp W₁ hW₁ = toDecomp W₂ hW₂ → W₁ = W₂ := by
    intro W₁ hW₁ W₂ hW₂ heq
    exact injective_greedyDecomposition hn (sigma_icc_piece_eq heq)
  have hsum_S_le :
      ∑ W ∈ S, Real.exp (birkhoffSum fullShiftMap potentialPsi n (sentinelConfig W)) ≤
        Real.exp 36 * ∑ d : DecompSigma, sigmaWeight d := by
    calc ∑ W ∈ S, Real.exp (birkhoffSum fullShiftMap potentialPsi n (sentinelConfig W))
        ≤ ∑ W ∈ S, (Real.exp 36 * ∏ i : Fin (greedyNumPieces W),
            pieceWeight (greedyPieceLen W i) (greedyPieceWord W i)) :=
          Finset.sum_le_sum hW_bound
      _ = Real.exp 36 * ∑ W ∈ S, ∏ i : Fin (greedyNumPieces W),
            pieceWeight (greedyPieceLen W i) (greedyPieceWord W i) := by
          rw [← Finset.mul_sum]
      _ = Real.exp 36 * ∑ W ∈ S.attach, sigmaWeight (toDecomp W.1 W.2) := by
          congr 1
          rw [← Finset.sum_attach]
          refine Finset.sum_congr rfl fun W _ ↦ ?_
          dsimp only [sigmaWeight]
          split_ifs with hval
          · rfl
          · exact False.elim (hval (htoDecomp_valid W.1 W.2))
      _ = Real.exp 36 * ∑ d ∈ S.attach.image (fun W ↦ toDecomp W.1 W.2), sigmaWeight d := by
          congr 1
          refine (Finset.sum_image fun W₁ _ W₂ _ h ↦ ?_).symm
          exact Subtype.ext (htoDecomp_inj W₁.1 W₁.2 W₂.1 W₂.2 h)
      _ ≤ Real.exp 36 * ∑ d : DecompSigma, sigmaWeight d := by
          refine mul_le_mul_of_nonneg_left
            (Finset.sum_le_univ_sum_of_nonneg fun d ↦ by
              dsimp only [sigmaWeight]
              split_ifs
              · exact Finset.prod_nonneg fun _ _ ↦ hpiece_nonneg _ _
              · exact le_rfl)
            (Real.exp_pos _).le
  have hsigma_eq :
      ∑ d : DecompSigma, sigmaWeight d =
        ∑ l ∈ Finset.Icc L_min n, decomposedPartitionSum n l codingRepOfWord := by
    rw [Fintype.sum_sigma]
    have hinner_l : ∀ l : Finset.Icc L_min n,
        ∑ y, sigmaWeight ⟨l, y⟩ = decomposedPartitionSum n l.1 codingRepOfWord := by
      intro l
      rw [Fintype.sum_sigma]
      have hinner : ∀ c : Fin l.1 → Fin (n + 1),
          (∑ w : Π i : Fin l.1, subshiftLanguage (c i).1,
            if isValidComp l.1 c then ∏ i : Fin l.1, pieceWeight (c i).1 (w i).1 else 0) =
          if isValidComp l.1 c then
            ∏ i : Fin l.1, ∑ U ∈ subshiftLanguage (c i).1, pieceWeight (c i).1 U
          else 0 := by
        intro c
        split_ifs
        · calc ∑ w : Π i : Fin l.1, subshiftLanguage (c i).1,
                  ∏ i : Fin l.1, pieceWeight (c i).1 (w i).1
              = ∏ i : Fin l.1, ∑ u : subshiftLanguage (c i).1, pieceWeight (c i).1 u.1 :=
                (Fintype.prod_sum (fun (i : Fin l.1) (u : subshiftLanguage (c i).1) ↦
                  pieceWeight (c i).1 u.1)).symm
            _ = ∏ i : Fin l.1, ∑ U ∈ subshiftLanguage (c i).1, pieceWeight (c i).1 U :=
                Finset.prod_congr rfl fun i _ ↦
                  Finset.sum_coe_sort (subshiftLanguage (c i).1) (pieceWeight (c i).1)
        · simp
      simp_rw [sigmaWeight, hinner]
      rw [← Finset.sum_filter]
      rfl
    simp_rw [hinner_l]
    exact Finset.sum_coe_sort (Finset.Icc L_min n)
      (fun l ↦ decomposedPartitionSum n l codingRepOfWord)
  let μβ := pushforwardMeasure.real (wordCyl [true])
  have hQ_sum_le :
      ∑ l ∈ Finset.Icc L_min n, decomposedPartitionSum n l codingRepOfWord ≤
        2 * ((1 : ℝ) / 2) ^ L_min * Real.exp (-2 * μβ * (n : ℝ)) := by
    calc ∑ l ∈ Finset.Icc L_min n, decomposedPartitionSum n l codingRepOfWord
        ≤ ∑ l ∈ Finset.Icc L_min n, (((1 : ℝ) / 2) ^ l * Real.exp (-2 * μβ * (n : ℝ))) :=
          Finset.sum_le_sum fun l _ ↦ decomposedPartitionSum_le n l codingRepOfWord
            (fun _ _ hU ↦ (codingRepOfWord_spec hU).1)
      _ = (∑ l ∈ Finset.Icc L_min n, ((1 : ℝ) / 2) ^ l) * Real.exp (-2 * μβ * (n : ℝ)) := by
          rw [← Finset.sum_mul]
      _ ≤ (2 * ((1 : ℝ) / 2) ^ L_min) * Real.exp (-2 * μβ * (n : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          by_cases hLn : L_min ≤ n
          · have hbij : ∑ l ∈ Finset.Icc L_min n, ((1 : ℝ) / 2) ^ l =
                ((1 : ℝ) / 2) ^ L_min * ∑ j ∈ Finset.range (n + 1 - L_min), ((1 : ℝ) / 2) ^ j := by
              rw [Finset.mul_sum]
              refine Finset.sum_bij (fun l _ ↦ l - L_min)
                (fun l hl ↦ by rw [Finset.mem_Icc] at hl; rw [Finset.mem_range]; omega)
                (fun l₁ hl₁ l₂ hl₂ h ↦ by rw [Finset.mem_Icc] at hl₁ hl₂; omega)
                (fun j hj ↦ ⟨L_min + j, Finset.mem_Icc.mpr ⟨by omega, by
                  rw [Finset.mem_range] at hj; omega⟩, by omega⟩)
                (fun l hl ↦ by
                  rw [Finset.mem_Icc] at hl
                  rw [← pow_add, Nat.add_sub_of_le hl.1])
            rw [hbij]
            have hgeom := geom_sum_eq (by norm_num : (1 : ℝ) / 2 ≠ 1) (n + 1 - L_min)
            have hdiv : ((1 / 2 : ℝ) ^ (n + 1 - L_min) - 1) / (1 / 2 - 1) =
                2 * (1 - (1 / 2 : ℝ) ^ (n + 1 - L_min)) := by ring
            have hpow_nn : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ (n + 1 - L_min) := by positivity
            have hhalf_nn : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ L_min := by positivity
            nlinarith
          · have hemp : Finset.Icc L_min n = ∅ := Finset.Icc_eq_empty (by omega)
            rw [hemp, Finset.sum_empty]
            positivity
  calc ∑ W ∈ S, Real.exp (birkhoffSum fullShiftMap potentialPsi n (sentinelConfig W))
      ≤ Real.exp 36 * ∑ d : DecompSigma, sigmaWeight d := hsum_S_le
    _ = Real.exp 36 * ∑ l ∈ Finset.Icc L_min n, decomposedPartitionSum n l codingRepOfWord := by
        rw [hsigma_eq]
    _ ≤ Real.exp 36 * (2 * ((1 : ℝ) / 2) ^ L_min * Real.exp (-2 * μβ * (n : ℝ))) :=
        mul_le_mul_of_nonneg_left hQ_sum_le (Real.exp_pos _).le
    _ = 2 * Real.exp 36 * ((1 : ℝ) / 2) ^ L_min * Real.exp (-2 * μβ * (n : ℝ)) := by ring

end Papers.arxiv_2601_19058
