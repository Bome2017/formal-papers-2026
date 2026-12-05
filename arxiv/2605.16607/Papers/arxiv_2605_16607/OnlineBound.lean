module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dániel Dobák, Eion Mulrenin, "Recursive
   upper bounds for the vertex online Ramsey game with applications to hypergraph Ramsey
   numbers", arXiv:2605.16607, https://arxiv.org/abs/2605.16607. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_16607.MainLemma
public import PaperLib.Combinatorics.Ramsey.VertexOnlineBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Recursive Upper Bounds for Vertex Online Ramsey Numbers (Theorem 1 and Multicolor Theorem)

Formalization of the recursive $q$-color and two-color upper bounds for $k$-uniform vertex online
Ramsey numbers and hypergraph Ramsey numbers from Sections 1 and 2 of `arXiv:2605.16607`, verified
under standard Lean axioms:

1. **Geometric-sum and word-injection counting bounds**:
   `sum_pow_le_sub_one`, `add_sum_mul_pow_le`, `card_le_sum_pow_of_injOn`, and
   `sum_length_le_sum_mul_pow_of_injOn`.
2. **Multicolor recursive theorem (Section 2)**:
   `builderWinsWithin_subroutineStrategy`, `exists_builderWinsWithin_subroutine`,
   `hypergraphRamsey_le_pow_vertexOnlineRamsey`, `vertexOnlineRamsey_le_mul_pow`, and
   `vertexOnlineRamsey_le_rpow_logb`.
3. **Two-color Theorem 1 and 3-uniform Conlon–Fox–Sudakov bound (Section 1)**:
   `exists_builderWinsWithin_two`, `hypergraphRamsey₂_le_two_pow_vertexOnlineRamsey₂`,
   `vertexOnlineRamsey₂_le_mul_two_pow`, `onlineBoundRelErr`,
   `vertexOnlineRamsey₂_le_two_rpow_asymptotic`, `onlineBoundRelErr_tendsto_zero`, and
   `hypergraphRamsey₂_three_le_cfs`.

## Main declarations

- `sum_pow_le_sub_one`, `add_sum_mul_pow_le`, `card_le_sum_pow_of_injOn`,
  `sum_length_le_sum_mul_pow_of_injOn`: word-counting and geometric-sum inequalities.
- `builderWinsWithin_subroutineStrategy`, `exists_builderWinsWithin_subroutine`,
  `hypergraphRamsey_le_pow_vertexOnlineRamsey`, `vertexOnlineRamsey_le_mul_pow`,
  `vertexOnlineRamsey_le_rpow_logb`: $q$-color recursive upper bounds.
- `exists_builderWinsWithin_two`, `hypergraphRamsey₂_le_two_pow_vertexOnlineRamsey₂`,
  `vertexOnlineRamsey₂_le_mul_two_pow`, `onlineBoundRelErr`,
  `vertexOnlineRamsey₂_le_two_rpow_asymptotic`, `onlineBoundRelErr_tendsto_zero`:
  two-color recursive bounds and asymptotic exponent form.
- `hypergraphRamsey₂_three_le_cfs`: Conlon–Fox–Sudakov $3$-uniform Ramsey bound.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2605.16607`):
- Eq. `(3)`: `hypergraphRamsey₂_three_le_cfs`
- Theorem 1, Eq. `(4)`, and Eq. `(5)`: `exists_builderWinsWithin_two`,
  `hypergraphRamsey₂_le_two_pow_vertexOnlineRamsey₂`, `vertexOnlineRamsey₂_le_mul_two_pow`,
  `onlineBoundRelErr`, `vertexOnlineRamsey₂_le_two_rpow_asymptotic`,
  `onlineBoundRelErr_tendsto_zero`
- Section 2 Multicolor Theorem, Eq. `(6)`, and Eq. `(7)`: `builderWinsWithin_subroutineStrategy`,
  `exists_builderWinsWithin_subroutine`, `hypergraphRamsey_le_pow_vertexOnlineRamsey`,
  `vertexOnlineRamsey_le_mul_pow`, `vertexOnlineRamsey_le_rpow_logb`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_16607

/-! ### 1. Counting and Geometric-Sum Lemmas -/

/-- Geometric partial-sum bound: for `2 ≤ q` and `1 ≤ m`,
`∑ i ∈ Finset.range m, q ^ i ≤ q ^ m - 1`. -/
theorem sum_pow_le_sub_one {q m : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m) :
    ∑ i ∈ Finset.range m, q ^ i ≤ q ^ m - 1 := by
  induction m, hm using Nat.le_induction with
  | base => simp; omega
  | succ m hm ih =>
    rw [Finset.sum_range_succ, pow_succ']
    have hpow : 1 ≤ q ^ m := Nat.one_le_pow m q (by omega)
    have hmul : 2 * q ^ m ≤ q * q ^ m := Nat.mul_le_mul_right (q ^ m) hq
    omega

/-- Weighted geometric-sum bound: for `2 ≤ q` and `1 ≤ m`,
`m + ∑ i ∈ Finset.range m, i * q ^ i ≤ m * q ^ m`. -/
theorem add_sum_mul_pow_le {q m : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m) :
    m + ∑ i ∈ Finset.range m, i * q ^ i ≤ m * q ^ m := by
  have hsum : ∑ i ∈ Finset.range m, i * q ^ i ≤ ∑ i ∈ Finset.range m, (m - 1) * q ^ i := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have him : i < m := Finset.mem_range.mp hi
    exact Nat.mul_le_mul_right (q ^ i) (by omega)
  rw [← Finset.mul_sum] at hsum
  have hmul : (m - 1) * ∑ i ∈ Finset.range m, q ^ i ≤ (m - 1) * (q ^ m - 1) :=
    Nat.mul_le_mul_left (m - 1) (sum_pow_le_sub_one hq hm)
  have hpow : 1 ≤ q ^ m := Nat.one_le_pow m q (by omega)
  have hdist : (m - 1) * (q ^ m - 1) + (m - 1) = (m - 1) * q ^ m := by
    calc (m - 1) * (q ^ m - 1) + (m - 1)
        = (m - 1) * (q ^ m - 1) + (m - 1) * 1 := by ring
      _ = (m - 1) * ((q ^ m - 1) + 1) := by rw [← Nat.mul_add]
      _ = (m - 1) * q ^ m := by rw [Nat.sub_add_cancel hpow]
  have hsplit : m * q ^ m = (m - 1) * q ^ m + q ^ m := by
    calc m * q ^ m = ((m - 1) + 1) * q ^ m := by rw [Nat.sub_add_cancel hm]
      _ = (m - 1) * q ^ m + q ^ m := by ring
  omega

private def wordOfSigma {m : ℕ} {κ : Type*} (w : Σ l : Fin m, (Fin l.1 → κ)) : List κ :=
  List.ofFn w.2

private def sigmaOfWord {m : ℕ} {κ : Type*} (l : List κ) (hl : l.length < m) :
    Σ l' : Fin m, (Fin l'.1 → κ) :=
  ⟨⟨l.length, hl⟩, fun j ↦ l[j.1]'j.2⟩

private lemma wordOfSigma_sigmaOfWord {m : ℕ} {κ : Type*} (l : List κ) (hl : l.length < m) :
    wordOfSigma (sigmaOfWord l hl) = l := by
  refine List.ext_getElem ?_ fun i hi₁ hi₂ ↦ ?_
  · simp [wordOfSigma, sigmaOfWord]
  · simp [wordOfSigma, sigmaOfWord]

private lemma card_sigma_fin_fun (m : ℕ) (κ : Type*) [Fintype κ] :
    Fintype.card (Σ l : Fin m, (Fin l.1 → κ)) = ∑ i ∈ Finset.range m, (Fintype.card κ) ^ i := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fun, Fintype.card_fin]
  exact Fin.sum_univ_eq_sum_range (fun i ↦ (Fintype.card κ) ^ i) m

private lemma sum_fst_sigma_fin_fun (m : ℕ) (κ : Type*) [Fintype κ] :
    ∑ w : (Σ l : Fin m, (Fin l.1 → κ)), w.1.1 =
      ∑ i ∈ Finset.range m, i * (Fintype.card κ) ^ i := by
  rw [Fintype.sum_sigma]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, smul_eq_mul]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ (Fintype.card κ) ^ i * i) m]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Word-counting cardinality bound: any `s : Finset ℕ` on which `f : ℕ → List κ` is injective
with `(f i).length < m` for all `i ∈ s` has cardinality at most
`∑ i ∈ Finset.range m, (Fintype.card κ) ^ i`. -/
theorem card_le_sum_pow_of_injOn {κ : Type*} [Fintype κ] {m : ℕ} {s : Finset ℕ}
    {f : ℕ → List κ} (hinj : Set.InjOn f (s : Set ℕ)) (hlen : ∀ i ∈ s, (f i).length < m) :
    s.card ≤ ∑ i ∈ Finset.range m, (Fintype.card κ) ^ i := by
  let φ : {i : ℕ // i ∈ s} → Σ l : Fin m, (Fin l.1 → κ) :=
    fun x ↦ sigmaOfWord (f x.1) (hlen x.1 x.2)
  have hφ : Function.Injective φ := fun x y hxy ↦ by
    have hdec := congrArg wordOfSigma hxy
    simp only [φ, wordOfSigma_sigmaOfWord] at hdec
    exact Subtype.ext (hinj x.2 y.2 hdec)
  calc s.card
      = Fintype.card {i : ℕ // i ∈ s} := (Fintype.card_coe s).symm
    _ ≤ Fintype.card (Σ l : Fin m, (Fin l.1 → κ)) := Fintype.card_le_of_injective φ hφ
    _ = ∑ i ∈ Finset.range m, (Fintype.card κ) ^ i := card_sigma_fin_fun m κ

/-- Word-counting total-length bound: any `s : Finset ℕ` on which `f : ℕ → List κ` is injective
with `(f i).length < m` for all `i ∈ s` satisfies
`∑ i ∈ s, (f i).length ≤ ∑ i ∈ Finset.range m, i * (Fintype.card κ) ^ i`. -/
theorem sum_length_le_sum_mul_pow_of_injOn {κ : Type*} [Fintype κ] {m : ℕ} {s : Finset ℕ}
    {f : ℕ → List κ} (hinj : Set.InjOn f (s : Set ℕ)) (hlen : ∀ i ∈ s, (f i).length < m) :
    ∑ i ∈ s, (f i).length ≤ ∑ i ∈ Finset.range m, i * (Fintype.card κ) ^ i := by
  classical
  let φ : {i : ℕ // i ∈ s} → Σ l : Fin m, (Fin l.1 → κ) :=
    fun x ↦ sigmaOfWord (f x.1) (hlen x.1 x.2)
  have hφ : Function.Injective φ := fun x y hxy ↦ by
    have hdec := congrArg wordOfSigma hxy
    simp only [φ, wordOfSigma_sigmaOfWord] at hdec
    exact Subtype.ext (hinj x.2 y.2 hdec)
  calc ∑ i ∈ s, (f i).length
      = ∑ x ∈ s.attach, (f x.1).length := (Finset.sum_attach s (fun i ↦ (f i).length)).symm
    _ = ∑ x ∈ s.attach, (φ x).1.1 := Finset.sum_congr rfl fun x _ ↦ rfl
    _ = ∑ w ∈ s.attach.image φ, w.1.1 :=
        (Finset.sum_image (f := fun w : (Σ l : Fin m, (Fin l.1 → κ)) ↦ w.1.1)
          fun x _ y _ hxy ↦ hφ hxy).symm
    _ ≤ ∑ w : (Σ l : Fin m, (Fin l.1 → κ)), w.1.1 :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    _ = ∑ i ∈ Finset.range m, i * (Fintype.card κ) ^ i := sum_fst_sigma_fin_fun m κ

/-! ### 2. Strategy Construction and Multicolor Bound -/

private lemma roundEdges_length_eq_sum (k : ℕ) {κ : Type*} (t : κ → ℕ)
    (P : Finset.OnlinePainter κ) (B_sub : Finset.VertexOnlineStrategy (k - 1) κ) (n : ℕ) :
    (roundEdges k t P B_sub n).length =
      ∑ i ∈ Finset.range n, (roundState k t P B_sub i).cur.length := by
  induction n with
  | zero => simp
  | succ n ih => rw [roundEdges_succ, roundState_edges_length, ih, Finset.sum_range_succ]

private lemma roundState_cur_of_lt_pred (k : ℕ) {κ : Type*} (t : κ → ℕ)
    (P : Finset.OnlinePainter κ) (B_sub : Finset.VertexOnlineStrategy (k - 1) κ)
    {i : ℕ} (hi : i < k - 1) :
    (roundState k t P B_sub i).cur = [] := by
  rw [roundState_def, subroutineFinalState_of_lt_pred t P B_sub (by simp [hi])]

private lemma le_of_roundState_won (k : ℕ) {κ : Type*} (t : κ → ℕ)
    (P : Finset.OnlinePainter κ) (B_sub : Finset.VertexOnlineStrategy (k - 1) κ)
    {n : ℕ} (hwon : (roundState k t P B_sub n).won = true) :
    k - 1 ≤ n := by
  by_contra hlt
  have hlt' : n < k - 1 := Nat.lt_of_not_le hlt
  rw [roundState_def, subroutineFinalState_of_lt_pred t P B_sub (by simp [hlt'])] at hwon
  simp at hwon

private lemma ge_two_of_subroutine_win {k V_sub m : ℕ} (hk : 2 ≤ k) {κ : Type*} [Finite κ]
    [Nonempty κ] {t : κ → ℕ} (ht : ∀ c, k < t c)
    {B_sub : Finset.VertexOnlineStrategy (k - 1) κ}
    (hWin : Finset.BuilderWinsWithin (k - 1) (fun c ↦ t c - 1) B_sub V_sub m) :
    2 ≤ m := by
  let c₀ : κ := Classical.arbitrary κ
  have hlt_sub : ∀ c, k - 1 < t c - 1 := fun c ↦ by have := ht c; omega
  have hlo := Finset.le_vertexOnlineRamsey_of_lt (by omega : 1 ≤ k - 1)
    (t := fun c ↦ t c - 1) hlt_sub c₀
  have hhi := Finset.vertexOnlineRamsey_le_of_builderWinsWithin hWin
  have hc₀ := ht c₀
  omega

/-- Recursive `k`-uniform strategy win bound: if `B_sub` wins the `(k - 1)`-uniform game for
targets `fun c ↦ t c - 1` within `m` edges, then `subroutineStrategy k B_sub` wins the
`k`-uniform game for `t` within `(Fintype.card κ) ^ m + k - 2` vertices and
`m * (Fintype.card κ) ^ m` edges. -/
theorem builderWinsWithin_subroutineStrategy {k : ℕ} (hk : 2 ≤ k) {κ : Type*} [Fintype κ]
    [Nontrivial κ] {t : κ → ℕ} (ht : ∀ c, k < t c) {V_sub m : ℕ}
    {B_sub : Finset.VertexOnlineStrategy (k - 1) κ}
    (hWin : Finset.BuilderWinsWithin (k - 1) (fun c ↦ t c - 1) B_sub V_sub m) :
    Finset.BuilderWinsWithin k t (subroutineStrategy k B_sub)
      ((Fintype.card κ) ^ m + k - 2) (m * (Fintype.card κ) ^ m) := by
  have hq : 2 ≤ Fintype.card κ := Fintype.one_lt_card
  have hm2 : 2 ≤ m := ge_two_of_subroutine_win hk ht hWin
  have hm1 : 1 ≤ m := by omega
  have hB : Finset.IsLegalVertexOnlineStrategy (k - 1) B_sub :=
    (Finset.builderWinsWithin_iff.mp hWin).1
  refine Finset.builderWinsWithin_iff.mpr ⟨isLegalVertexOnlineStrategy_subroutineStrategy hk hB,
    fun P ↦ ?_⟩
  set q := Fintype.card κ
  set V := q ^ m + k - 2
  have hqm : 2 ≤ q ^ m := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ q ^ 1 := Nat.pow_le_pow_left hq 1
      _ ≤ q ^ m := Nat.pow_le_pow_right (by omega) hm1
  have hkV : k - 2 ≤ V := by omega
  rcases playVertexOnlineGame_subroutineStrategy_cases hk (fun c ↦ (ht c).le) P B_sub V with
    ⟨_, hprev⟩ | ⟨n, hnV, hprev, hwon, hgame⟩
  · exfalso
    let f : ℕ → List κ := fun i ↦ (roundState k t P B_sub i).cur.map Prod.snd
    have hinj : Set.InjOn f (Finset.Ico (k - 2) V : Set ℕ) := by
      intro i hi j hj heq
      simp only [Finset.coe_Ico, Set.mem_Ico] at hi hj
      exact roundState_cur_colors_injOn hk t P hB hprev hi.1 hj.1 hi.2 hj.2 heq
    have hlen : ∀ i ∈ Finset.Ico (k - 2) V, (f i).length < m := fun i hi ↦ by
      have hiV : i < V := (Finset.mem_Ico.mp hi).2
      have hle := roundState_cur_length_le_sub_one_of_not_won hk ht P hWin hprev hiV
      dsimp only [f]
      rw [List.length_map]
      omega
    have hcard := (card_le_sum_pow_of_injOn hinj hlen).trans (sum_pow_le_sub_one hq hm1)
    rw [Nat.card_Ico] at hcard
    dsimp only [V, q] at hcard hqm
    omega
  · rw [hgame]
    refine ⟨rfl, hnV, ?_⟩
    have hkn : k - 1 ≤ n := le_of_roundState_won k t P B_sub hwon
    have hk2n : k - 2 ≤ n := by omega
    have hcur_n : (roundState k t P B_sub n).cur.length ≤ m :=
      roundState_cur_length_le_of_won hk ht P hWin hprev hkn hwon
    let f : ℕ → List κ := fun i ↦ (roundState k t P B_sub i).cur.map Prod.snd
    have hinj : Set.InjOn f (Finset.Ico (k - 2) n : Set ℕ) := by
      intro i hi j hj heq
      simp only [Finset.coe_Ico, Set.mem_Ico] at hi hj
      exact roundState_cur_colors_injOn hk t P hB hprev hi.1 hj.1 hi.2 hj.2 heq
    have hlen : ∀ i ∈ Finset.Ico (k - 2) n, (f i).length < m := fun i hi ↦ by
      have hin : i < n := (Finset.mem_Ico.mp hi).2
      have hle := roundState_cur_length_le_sub_one_of_not_won hk ht P hWin hprev hin
      dsimp only [f]
      rw [List.length_map]
      omega
    have hsum_ico : ∑ i ∈ Finset.Ico (k - 2) n, (roundState k t P B_sub i).cur.length ≤
        ∑ i ∈ Finset.range m, i * q ^ i := by
      have h := sum_length_le_sum_mul_pow_of_injOn hinj hlen
      simpa only [f, List.length_map] using h
    have hsum_zero : ∑ i ∈ Finset.range (k - 2), (roundState k t P B_sub i).cur.length = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hik : i < k - 1 := by have := Finset.mem_range.mp hi; omega
      rw [roundState_cur_of_lt_pred k t P B_sub hik, List.length_nil]
    have hsplit : ∑ i ∈ Finset.range n, (roundState k t P B_sub i).cur.length =
        ∑ i ∈ Finset.range (k - 2), (roundState k t P B_sub i).cur.length +
          ∑ i ∈ Finset.Ico (k - 2) n, (roundState k t P B_sub i).cur.length :=
      (Finset.sum_range_add_sum_Ico _ hk2n).symm
    have hed_le : (roundEdges k t P B_sub n).length ≤ ∑ i ∈ Finset.range m, i * q ^ i := by
      rw [roundEdges_length_eq_sum, hsplit, hsum_zero, zero_add]
      exact hsum_ico
    rw [roundState_edges_length]
    exact (Nat.add_le_add hed_le hcur_n).trans
      (by rw [Nat.add_comm]; exact add_sum_mul_pow_le hq hm1)

/-- Existential multicolor recursive strategy bound: setting
`m := Finset.vertexOnlineRamsey (k - 1) (fun c ↦ t c - 1)`, Builder has a `k`-uniform strategy
winning within `(Fintype.card κ) ^ m + k - 2` vertices and `m * (Fintype.card κ) ^ m` edges. -/
theorem exists_builderWinsWithin_subroutine {k : ℕ} (hk : 2 ≤ k) {κ : Type*} [Fintype κ]
    [Nontrivial κ] {t : κ → ℕ} (ht : ∀ c, k < t c) :
    let m := Finset.vertexOnlineRamsey (k - 1) (fun c ↦ t c - 1)
    ∃ B : Finset.VertexOnlineStrategy k κ,
      Finset.BuilderWinsWithin k t B ((Fintype.card κ) ^ m + k - 2)
        (m * (Fintype.card κ) ^ m) := by
  obtain ⟨B_sub, _, hWin⟩ :=
    Finset.exists_builderWinsWithin_vertexOnlineRamsey (by omega : 1 ≤ k - 1) (fun c ↦ t c - 1)
  exact ⟨subroutineStrategy k B_sub, builderWinsWithin_subroutineStrategy hk ht hWin⟩

/-- Multicolor hypergraph Ramsey recursive bound:
`hypergraphRamsey k t ≤ q ^ (vertexOnlineRamsey (k - 1) (fun c ↦ t c - 1)) + k - 2`,
where `q = Fintype.card κ`. -/
theorem hypergraphRamsey_le_pow_vertexOnlineRamsey {k : ℕ} (hk : 2 ≤ k) {κ : Type*} [Fintype κ]
    [Nontrivial κ] {t : κ → ℕ} (ht : ∀ c, k < t c) :
    Finset.hypergraphRamsey k t ≤
      (Fintype.card κ) ^ (Finset.vertexOnlineRamsey (k - 1) (fun c ↦ t c - 1)) + k - 2 := by
  obtain ⟨B, hB⟩ := exists_builderWinsWithin_subroutine hk ht
  exact Finset.hypergraphRamsey_le_of_builderWinsWithin hB

/-- Multicolor vertex online Ramsey product bound:
`vertexOnlineRamsey k t ≤ m * (Fintype.card κ) ^ m` where
`m = vertexOnlineRamsey (k - 1) (fun c ↦ t c - 1)`. -/
theorem vertexOnlineRamsey_le_mul_pow {k : ℕ} (hk : 2 ≤ k) {κ : Type*} [Fintype κ]
    [Nontrivial κ] {t : κ → ℕ} (ht : ∀ c, k < t c) :
    Finset.vertexOnlineRamsey k t ≤
      Finset.vertexOnlineRamsey (k - 1) (fun c ↦ t c - 1) *
        (Fintype.card κ) ^ (Finset.vertexOnlineRamsey (k - 1) (fun c ↦ t c - 1)) := by
  obtain ⟨B, hB⟩ := exists_builderWinsWithin_subroutine hk ht
  exact Finset.vertexOnlineRamsey_le_of_builderWinsWithin hB

/-- Multicolor vertex online Ramsey exponential-logarithmic bound:
`(vertexOnlineRamsey k t : ℝ) ≤ q ^ (m + logb q m)` where `q = Fintype.card κ` and
`m = vertexOnlineRamsey (k - 1) (fun c ↦ t c - 1)`. -/
theorem vertexOnlineRamsey_le_rpow_logb {k : ℕ} (hk : 2 ≤ k) {κ : Type*} [Fintype κ]
    [Nontrivial κ] {t : κ → ℕ} (ht : ∀ c, k < t c) :
    (Finset.vertexOnlineRamsey k t : ℝ) ≤
      (Fintype.card κ : ℝ) ^
        ((Finset.vertexOnlineRamsey (k - 1) (fun c ↦ t c - 1) : ℝ) +
          Real.logb (Fintype.card κ) (Finset.vertexOnlineRamsey (k - 1) (fun c ↦ t c - 1))) := by
  set q := Fintype.card κ
  set m := Finset.vertexOnlineRamsey (k - 1) (fun c ↦ t c - 1)
  have hq : 2 ≤ q := Fintype.one_lt_card
  let c₀ : κ := Classical.arbitrary κ
  have hm_ge : 2 ≤ m := by
    have hlo := Finset.le_vertexOnlineRamsey_of_lt (by omega : 1 ≤ k - 1)
      (t := fun c ↦ t c - 1) (fun c ↦ by have := ht c; omega) c₀
    have hc₀ := ht c₀
    omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq_ne : (q : ℝ) ≠ 1 := by exact_mod_cast (by omega : q ≠ 1)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hnat : (Finset.vertexOnlineRamsey k t : ℝ) ≤ (m : ℝ) * (q : ℝ) ^ m := by
    exact_mod_cast vertexOnlineRamsey_le_mul_pow hk ht
  calc (Finset.vertexOnlineRamsey k t : ℝ)
      ≤ (m : ℝ) * (q : ℝ) ^ m := hnat
    _ = (q : ℝ) ^ (m : ℝ) * (q : ℝ) ^ Real.logb (q : ℝ) (m : ℝ) := by
        rw [Real.rpow_logb hq_pos hq_ne hm_pos, Real.rpow_natCast, mul_comm]
    _ = (q : ℝ) ^ ((m : ℝ) + Real.logb (q : ℝ) (m : ℝ)) :=
        (Real.rpow_add hq_pos _ _).symm

/-! ### 3. Two-Color Theorem and Conlon–Fox–Sudakov 3-Uniform Bound -/

/-- Existential two-color recursive strategy bound: setting
`m := Finset.vertexOnlineRamsey₂ (k - 1) (s - 1) (t - 1)`, Builder has a `k`-uniform two-color
strategy winning within `2 ^ m + k - 2` vertices and `m * 2 ^ m` edges. -/
theorem exists_builderWinsWithin_two {k s t : ℕ} (hk : 2 ≤ k) (hs : k < s) (ht : k < t) :
    let m := Finset.vertexOnlineRamsey₂ (k - 1) (s - 1) (t - 1)
    ∃ B : Finset.VertexOnlineStrategy k (Fin 2),
      Finset.BuilderWinsWithin k (Fin.cases s (fun _ : Fin 1 ↦ t)) B
        (2 ^ m + k - 2) (m * 2 ^ m) := by
  have hlt : ∀ c : Fin 2, k < Fin.cases s (fun _ : Fin 1 ↦ t) c := fun ⟨i, hi⟩ ↦
    match i, hi with
    | 0, _ => hs
    | 1, _ => ht
  have htf : (fun c : Fin 2 ↦ Fin.cases s (fun _ : Fin 1 ↦ t) c - 1) =
      Fin.cases (s - 1) (fun _ : Fin 1 ↦ t - 1) := by
    ext ⟨i, hi⟩
    match i, hi with
    | 0, _ => rfl
    | 1, _ => rfl
  have hm_eq : Finset.vertexOnlineRamsey (k - 1)
        (fun c : Fin 2 ↦ Fin.cases s (fun _ : Fin 1 ↦ t) c - 1) =
      Finset.vertexOnlineRamsey₂ (k - 1) (s - 1) (t - 1) := by
    rw [Finset.vertexOnlineRamsey₂_def, htf]
  simpa only [Fintype.card_fin, hm_eq] using exists_builderWinsWithin_subroutine hk hlt

/-- Two-color hypergraph Ramsey recursive bound:
`hypergraphRamsey₂ k s t ≤ 2 ^ (vertexOnlineRamsey₂ (k - 1) (s - 1) (t - 1)) + k - 2`. -/
theorem hypergraphRamsey₂_le_two_pow_vertexOnlineRamsey₂ {k s t : ℕ} (hk : 2 ≤ k)
    (hs : k < s) (ht : k < t) :
    Finset.hypergraphRamsey₂ k s t ≤
      2 ^ (Finset.vertexOnlineRamsey₂ (k - 1) (s - 1) (t - 1)) + k - 2 := by
  obtain ⟨B, hB⟩ := exists_builderWinsWithin_two hk hs ht
  exact Finset.hypergraphRamsey₂_le_of_builderWinsWithin hB

/-- Two-color vertex online Ramsey recursive bound:
`vertexOnlineRamsey₂ k s t ≤ m * 2 ^ m`, where
`m = vertexOnlineRamsey₂ (k - 1) (s - 1) (t - 1)`. -/
theorem vertexOnlineRamsey₂_le_mul_two_pow {k s t : ℕ} (hk : 2 ≤ k) (hs : k < s) (ht : k < t) :
    Finset.vertexOnlineRamsey₂ k s t ≤
      Finset.vertexOnlineRamsey₂ (k - 1) (s - 1) (t - 1) *
        2 ^ (Finset.vertexOnlineRamsey₂ (k - 1) (s - 1) (t - 1)) := by
  obtain ⟨B, hB⟩ := exists_builderWinsWithin_two hk hs ht
  exact Finset.vertexOnlineRamsey₂_le_of_builderWinsWithin hB

/-- Relative logarithmic error term `logb 2 m / m` in the asymptotic exponent
`(1 + o(1)) * m` where `m = vertexOnlineRamsey₂ (k - 1) (s - 1) (t - 1)`. -/
noncomputable def onlineBoundRelErr (k s t : ℕ) : ℝ :=
  Real.logb 2 (Finset.vertexOnlineRamsey₂ (k - 1) (s - 1) (t - 1)) /
    (Finset.vertexOnlineRamsey₂ (k - 1) (s - 1) (t - 1))

/-- Definitional unfolding of `onlineBoundRelErr`. -/
lemma onlineBoundRelErr_def (k s t : ℕ) :
    onlineBoundRelErr k s t =
      Real.logb 2 (Finset.vertexOnlineRamsey₂ (k - 1) (s - 1) (t - 1)) /
        (Finset.vertexOnlineRamsey₂ (k - 1) (s - 1) (t - 1)) := by
  rfl

/-- Asymptotic-form two-color vertex online Ramsey bound with explicit nonnegative relative error:
for `2 ≤ k < s, t`, `0 ≤ onlineBoundRelErr k s t` and
`(vertexOnlineRamsey₂ k s t : ℝ) ≤ (2 : ℝ) ^ ((1 + onlineBoundRelErr k s t) * m)`. -/
theorem vertexOnlineRamsey₂_le_two_rpow_asymptotic {k s t : ℕ} (hk : 2 ≤ k)
    (hs : k < s) (ht : k < t) :
    0 ≤ onlineBoundRelErr k s t ∧
      (Finset.vertexOnlineRamsey₂ k s t : ℝ) ≤
        (2 : ℝ) ^ ((1 + onlineBoundRelErr k s t) *
          (Finset.vertexOnlineRamsey₂ (k - 1) (s - 1) (t - 1) : ℝ)) := by
  set m := Finset.vertexOnlineRamsey₂ (k - 1) (s - 1) (t - 1)
  have hlo := Finset.le_vertexOnlineRamsey₂_of_lt (by omega : 1 ≤ k - 1)
    (by omega : k - 1 < s - 1) (by omega : k - 1 < t - 1)
  have hm_ge : 2 ≤ m := by
    have := le_max_left (s - 1) (t - 1)
    omega
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hlog_nn : 0 ≤ Real.logb 2 (m : ℝ) := Real.logb_nonneg (by norm_num) hm_ge1
  refine ⟨by rw [onlineBoundRelErr_def]; exact div_nonneg hlog_nn hm_pos.le, ?_⟩
  have hexp : (1 + onlineBoundRelErr k s t) * (m : ℝ) = (m : ℝ) + Real.logb 2 (m : ℝ) := by
    rw [onlineBoundRelErr_def, add_mul, one_mul, div_mul_cancel₀ _ hm_ne]
  rw [hexp, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
    Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hm_pos,
    Real.rpow_natCast, mul_comm]
  exact_mod_cast vertexOnlineRamsey₂_le_mul_two_pow hk hs ht

/-- Vanishing of the relative error term `onlineBoundRelErr k p.1 p.2` as `max p.1 p.2 → ∞`
subject to `k < p.1 ∧ k < p.2` for fixed `2 ≤ k`. -/
theorem onlineBoundRelErr_tendsto_zero {k : ℕ} (hk : 2 ≤ k) :
    Filter.Tendsto (fun p : ℕ × ℕ ↦ onlineBoundRelErr k p.1 p.2)
      (Filter.comap (fun p : ℕ × ℕ ↦ max p.1 p.2) Filter.atTop ⊓
        Filter.principal {p : ℕ × ℕ | k < p.1 ∧ k < p.2})
      (nhds 0) := by
  have hdiv : Filter.Tendsto (fun x : ℝ ↦ Real.logb 2 x / x) Filter.atTop (nhds 0) := by
    simpa using Real.tendsto_pow_logb_div_mul_add_atTop (b := 2) 1 0 1 one_ne_zero
  have hgrow : Filter.Tendsto
      (fun p : ℕ × ℕ ↦ (Finset.vertexOnlineRamsey₂ (k - 1) (p.1 - 1) (p.2 - 1) : ℝ))
      (Filter.comap (fun p : ℕ × ℕ ↦ max p.1 p.2) Filter.atTop ⊓
        Filter.principal {p : ℕ × ℕ | k < p.1 ∧ k < p.2})
      Filter.atTop := by
    rw [Filter.tendsto_atTop]
    intro M
    let N : ℕ := Nat.ceil M + 1
    have hmem_comap : {p : ℕ × ℕ | N ≤ max p.1 p.2} ∈
        Filter.comap (fun p : ℕ × ℕ ↦ max p.1 p.2) Filter.atTop :=
      Filter.mem_comap.mpr ⟨Set.Ici N, Filter.Ici_mem_atTop N, fun _ hp ↦ hp⟩
    have hmem_prin : {p : ℕ × ℕ | k < p.1 ∧ k < p.2} ∈
        Filter.principal {p : ℕ × ℕ | k < p.1 ∧ k < p.2} :=
      Filter.mem_principal_self _
    filter_upwards [Filter.inter_mem_inf hmem_comap hmem_prin] with p ⟨hpN, hp1, hp2⟩
    have hlo := Finset.le_vertexOnlineRamsey₂_of_lt (by omega : 1 ≤ k - 1)
      (by omega : k - 1 < p.1 - 1) (by omega : k - 1 < p.2 - 1)
    have hpN' : Nat.ceil M + 1 ≤ max p.1 p.2 := hpN
    have hnat : Nat.ceil M ≤ Finset.vertexOnlineRamsey₂ (k - 1) (p.1 - 1) (p.2 - 1) := by
      omega
    exact (Nat.le_ceil M).trans (by exact_mod_cast hnat)
  simpa only [onlineBoundRelErr_def, Function.comp_def] using hdiv.comp hgrow

/-- Conlon–Fox–Sudakov 3-uniform hypergraph Ramsey bound: for `3 < s` and `3 < t`,
`hypergraphRamsey₂ 3 s t ≤ 2 ^ ((s + t - 4) * (s + t - 2).choose (s - 1)) + 1`. -/
theorem hypergraphRamsey₂_three_le_cfs {s t : ℕ} (hs : 3 < s) (ht : 3 < t) :
    Finset.hypergraphRamsey₂ 3 s t ≤ 2 ^ ((s + t - 4) * (s + t - 2).choose (s - 1)) + 1 := by
  have h1 : Finset.hypergraphRamsey₂ 3 s t ≤
      2 ^ Finset.vertexOnlineRamsey₂ 2 (s - 1) (t - 1) + 1 := by
    have h0 := hypergraphRamsey₂_le_two_pow_vertexOnlineRamsey₂ (by omega : 2 ≤ 3) hs ht
    rw [show (3 : ℕ) - 1 = 2 by rfl, Nat.add_sub_assoc (by omega : 2 ≤ 3)] at h0
    exact h0
  have h2 : Finset.vertexOnlineRamsey₂ 2 (s - 1) (t - 1) ≤ Finset.vertexOnlineRamsey₂ 2 s t :=
    Finset.vertexOnlineRamsey₂_mono (by omega : 1 ≤ 2) (Nat.sub_le s 1) (Nat.sub_le t 1)
  have h3 := h2.trans (Finset.vertexOnlineRamsey₂_two_le_cfs (by omega) (by omega) (by omega))
  exact h1.trans (Nat.add_le_add_right (Nat.pow_le_pow_right (by omega : 0 < 2) h3) 1)

end Papers.arxiv_2605_16607
