module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Azem Adibelli and István Tomon, "Ramsey
   theory of low-degree semialgebraic relations", arXiv:2602.18316 (v1),
   https://arxiv.org/abs/2602.18316v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_18316.Defs
public import Papers.arxiv_2602_18316.ExponentialSeq

/-!
# Degree-`1` Semilinear and Quasi-Algebraic Single-Exponential Ramsey Bounds

This module formalizes the Jin–Tomon single-exponential Ramsey bound (`N ≤ 2 ^ (n ^ C)`) for
`r`-uniform quasi-algebraic hypergraphs of complexity `(1, m)` and semilinear hypergraphs of
description complexity `(d, 1, m)` (uniformly across ambient dimension `d`), supplying the `D = 1`
case of the main theorem of Azem Adibelli and István Tomon, *Ramsey theory of low-degree
semialgebraic relations* (`arXiv:2602.18316v1`), under standard Lean axioms.

## Main declarations

- `exists_constant_sign_of_weaklyExponential_sum`: polynomial-loss dominant-term extraction for
  families of shifted sums of unary weakly-exponential sequences.
- `exists_isHomogeneous_quasiAlgebraic_one`: single-exponential Ramsey bound
  `Fintype.card W ≤ 2 ^ (T.card ^ C)` for `r`-uniform quasi-algebraic hypergraphs of complexity
  `(1, m)`.
- `exists_isHomogeneous_semialgebraic_one`: single-exponential Jin–Tomon Ramsey bound
  `Fintype.card W ≤ 2 ^ (T.card ^ C)` for `r`-uniform semilinear hypergraphs of description
  complexity `(d, 1, m)`, uniformly in `d`.

## Source correspondence

- `semialgebraic.tex`:
  - Section 1 (lines 82–84): semilinear hypergraph Ramsey bound `R_r^{d, 1, m}(n) ≤ 2 ^ (n^{O(1)})`
    (`exists_isHomogeneous_semialgebraic_one`).
  - Section 3 (lines 209–211): reduction of `1`-dependent / linear tuple functions via simultaneous
    shifted-exponential extraction and polynomial-size dominant-term stabilization
    (`exists_constant_sign_of_weaklyExponential_sum`, `exists_isHomogeneous_quasiAlgebraic_one`).
  - Section 5.3 (line 635): invocation of the `D = 1` single-exponential bound (`N ≤ 2 ^ (n^{O(1)})`
    vs. `K = 4 > 3 = 3 * 1 ^ 3`) to cover `D = 1` in the main theorem.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_18316

/-! ### Degenerate-uniformity, small-subset homogeneity, and `1`-dependent decomposition -/

private lemma isHomogeneous_of_card_le {r : ℕ} {V : Type*} (H : TauCeti.UniformHypergraph r V)
    {S : Finset V} (hS : S.card ≤ r) : IsHomogeneous H S := by
  classical
  rcases lt_or_eq_of_le hS with hlt | hEq
  · exact isHomogeneous_iff.mpr (Or.inl (isClique_of_card_lt H hlt))
  · by_cases hmem : S ∈ H.edges
    · exact isHomogeneous_iff.mpr (Or.inl (isClique_iff.mpr fun e he heS ↦
        Finset.eq_of_subset_of_card_le heS (by omega) ▸ hmem))
    · refine isHomogeneous_iff.mpr
        (Or.inr (TauCeti.UniformHypergraph.isStrongIndep_iff.mpr fun e he heS ↦ ?_))
      have he_card : e.card = r := H.edge_card e he
      exact hmem (Finset.eq_of_subset_of_card_le heS (by omega) ▸ he)

private lemma exists_isHomogeneous_uniform_zero {W : Type*} [Fintype W]
    (H : TauCeti.UniformHypergraph 0 W) :
    ∃ T : Finset W, IsHomogeneous H T ∧ Fintype.card W ≤ 2 ^ (T.card ^ 1) ∧
      (1 ≤ Fintype.card W → 1 ≤ T.card) := by
  classical
  refine ⟨Finset.univ, ?_, ?_, fun h ↦ by simpa using h⟩
  · by_cases hmem : (∅ : Finset W) ∈ H.edges
    · exact isHomogeneous_iff.mpr (Or.inl (isClique_iff.mpr fun e he _ ↦
        Finset.card_eq_zero.mp he ▸ hmem))
    · exact isHomogeneous_iff.mpr (Or.inr (TauCeti.UniformHypergraph.isStrongIndep_iff.mpr
        fun e he _ ↦ hmem (Finset.card_eq_zero.mp (H.edge_card e he) ▸ he)))
  · simpa using (Fintype.card W).lt_two_pow_self.le

private lemma exists_isHomogeneous_uniform_one {W : Type*} [Fintype W]
    (H : TauCeti.UniformHypergraph 1 W) :
    ∃ T : Finset W, IsHomogeneous H T ∧ Fintype.card W ≤ 2 ^ (T.card ^ 2) ∧
      (1 ≤ Fintype.card W → 1 ≤ T.card) := by
  classical
  let Win : Finset W := Finset.univ.filter fun w ↦ ({w} : Finset W) ∈ H.edges
  let Wout : Finset W := Finset.univ.filter fun w ↦ ({w} : Finset W) ∉ H.edges
  have hsum : Win.card + Wout.card = Fintype.card W := by
    simpa [Win, Wout] using Finset.card_filter_add_card_filter_not
      (fun w : W ↦ ({w} : Finset W) ∈ H.edges) (s := Finset.univ)
  have hWin : IsHomogeneous H Win :=
    isHomogeneous_iff.mpr (Or.inl (isClique_iff.mpr fun e he hW ↦ by
      obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp he
      exact (Finset.mem_filter.mp (hW (Finset.mem_singleton_self w))).2))
  have hWout : IsHomogeneous H Wout := isHomogeneous_iff.mpr
    (Or.inr (TauCeti.UniformHypergraph.isStrongIndep_iff.mpr fun e he hW ↦ by
      obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp (H.edge_card e he)
      exact (Finset.mem_filter.mp (hW (Finset.mem_singleton_self w))).2 he))
  let T : Finset W := if Win.card ≥ Wout.card then Win else Wout
  have hT_hom : IsHomogeneous H T := by dsimp [T]; split_ifs; exacts [hWin, hWout]
  have hN_le : Fintype.card W ≤ 2 * T.card := by dsimp [T]; split_ifs <;> omega
  refine ⟨T, hT_hom, ?_, fun _ ↦ by omega⟩
  rcases lt_or_ge T.card 2 with ht2 | ht2
  · rcases eq_or_ne T.card 0 with h0 | h1
    · rw [h0] at hN_le ⊢; omega
    · have ht1 : T.card = 1 := by omega
      rw [ht1] at hN_le ⊢; omega
  · have hsq : 2 * T.card ≤ T.card ^ 2 := by rw [sq]; nlinarith
    exact hN_le.trans (hsq.trans (T.card ^ 2).lt_two_pow_self.le)

private def finEquivOrderEmbOne (r : ℕ) : Fin r ≃ (Fin 1 ↪o Fin r) where
  toFun := singletonOrderEmb
  invFun I := I 0
  left_inv i := singletonOrderEmb_apply i 0
  right_inv I := by ext k; rw [Fin.eq_zero k, singletonOrderEmb_apply]

private lemma exists_unary_sum_of_isDDependent_one {A : Type*} [LinearOrder A] {r : ℕ}
    {f : (Fin r ↪o A) → ℝ} (hf : IsDDependent 1 f) :
    ∃ ψ : Fin r → A → ℝ, ∀ a : Fin r ↪o A, f a = ∑ i : Fin r, ψ i (a i) := by
  obtain ⟨φ, hφ⟩ := isDDependent_iff.mp hf
  refine ⟨fun i x ↦ φ (singletonOrderEmb i) (singletonOrderEmb x), fun a ↦ ?_⟩
  rw [hφ a, ← (finEquivOrderEmbOne r).sum_comp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsub : subTuple a (finEquivOrderEmbOne r i) = singletonOrderEmb (a i) := by
    ext k; dsimp [finEquivOrderEmbOne]
    rw [Fin.eq_zero k, subTuple_apply, singletonOrderEmb_apply, singletonOrderEmb_apply]
  rw [hsub]; rfl

/-! ### Generic downward-closed polynomial subset refinement -/

private def iterPolyConst (K₀ E₀ : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | s + 1 => let p := iterPolyConst K₀ E₀ s; (p.1 * K₀ ^ p.2, E₀ * p.2)

private lemma one_le_iterPolyConst {K₀ E₀ : ℕ} (hK₀ : 1 ≤ K₀) (hE₀ : 1 ≤ E₀) (s : ℕ) :
    1 ≤ (iterPolyConst K₀ E₀ s).1 ∧ 1 ≤ (iterPolyConst K₀ E₀ s).2 := by
  induction s with
  | zero => simp [iterPolyConst]
  | succ s ih =>
    simp only [iterPolyConst]
    exact ⟨Nat.mul_pos ih.1 (Nat.one_le_pow _ _ hK₀), Nat.mul_pos hE₀ ih.2⟩

private lemma exists_subset_forall_of_step {B : Type*} {K₀ E₀ : ℕ} (hK₀ : 1 ≤ K₀) (hE₀ : 1 ≤ E₀) :
    ∀ (s : ℕ) {P : Fin s → Finset B → Prop}
      (_hmono : ∀ (idx : Fin s) ⦃V W : Finset B⦄, V ⊆ W → P idx W → P idx V)
      (_hstep : ∀ (idx : Fin s) (U : Finset B),
        ∃ U' ⊆ U, P idx U' ∧ U.card ≤ K₀ * (max U'.card 1) ^ E₀) (U : Finset B),
      ∃ U' ⊆ U, (∀ idx : Fin s, P idx U') ∧
        U.card ≤ (iterPolyConst K₀ E₀ s).1 * (max U'.card 1) ^ (iterPolyConst K₀ E₀ s).2
  | 0, _, _, _, U => ⟨U, Finset.Subset.rfl, fun idx ↦ idx.elim0, by
      simp only [iterPolyConst, pow_one, one_mul]; exact le_max_left _ _⟩
  | s + 1, P, hmono, hstep, U => by
      obtain ⟨U₁, hU₁U, hPU₁, hcard₁⟩ := exists_subset_forall_of_step hK₀ hE₀ s
        (P := fun j ↦ P j.castSucc) (fun j _ _ hVW hW ↦ hmono j.castSucc hVW hW)
        (fun j V ↦ hstep j.castSucc V) U
      obtain ⟨U₂, hU₂U₁, hPlast, hcard₂⟩ := hstep (Fin.last s) U₁
      refine ⟨U₂, hU₂U₁.trans hU₁U,
        fun idx ↦ Fin.lastCases hPlast (fun j ↦ hmono j.castSucc hU₂U₁ (hPU₁ j)) idx, ?_⟩
      simp only [iterPolyConst]
      set Ks := (iterPolyConst K₀ E₀ s).1; set Es := (iterPolyConst K₀ E₀ s).2
      have hpos : 1 ≤ K₀ * (max U₂.card 1) ^ E₀ := Nat.mul_pos hK₀ (Nat.one_le_pow E₀ _ (by omega))
      calc U.card ≤ Ks * (max U₁.card 1) ^ Es := hcard₁
        _ ≤ Ks * (K₀ * (max U₂.card 1) ^ E₀) ^ Es :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (max_le hcard₂ hpos) _)
        _ = Ks * K₀ ^ Es * (max U₂.card 1) ^ (E₀ * Es) := by rw [mul_pow, ← pow_mul, mul_assoc]

/-! ### Unary stabilization, constant-gap separation, and pairwise gap extraction -/

private def gapFactor (r : ℕ) : ℝ := 4 * (r : ℝ) + 4

private lemma gapFactor_ge_four (r : ℕ) : (4 : ℝ) ≤ gapFactor r := by
  have : (0 : ℝ) ≤ r := Nat.cast_nonneg r; dsimp [gapFactor]; linarith

private lemma gapFactor_pos (r : ℕ) : 0 < gapFactor r :=
  lt_of_lt_of_le (by norm_num) (gapFactor_ge_four r)

private def kGap (r : ℕ) : ℕ := 2 * (4 * r + 4)

private lemma gapFactor_sq_le_two_pow (r : ℕ) : gapFactor r ^ 2 ≤ (2 : ℝ) ^ kGap r := by
  have hnat : (4 * r + 4) ^ 2 ≤ 2 ^ (2 * (4 * r + 4)) := by
    calc (4 * r + 4) ^ 2 ≤ (2 ^ (4 * r + 4)) ^ 2 :=
        Nat.pow_le_pow_left (4 * r + 4).lt_two_pow_self.le 2
      _ = 2 ^ (2 * (4 * r + 4)) := by rw [← pow_mul, mul_comm]
  have hcast : ((4 * r + 4 : ℕ) : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 * (4 * r + 4)) := by exact_mod_cast hnat
  simpa [gapFactor, kGap] using hcast

private def HasUniformStrictSign {B : Type*} (g : B → ℝ) (U : Finset B) : Prop :=
  (∀ x ∈ U, g x = 0) ∨ (∀ x ∈ U, 0 < g x) ∨ (∀ x ∈ U, g x < 0)

private lemma HasUniformStrictSign.mono {B : Type*} {g : B → ℝ} {V W : Finset B} (hVW : V ⊆ W)
    (hW : HasUniformStrictSign g W) : HasUniformStrictSign g V :=
  hW.elim (fun h ↦ Or.inl fun x hx ↦ h x (hVW hx)) fun h ↦
    h.elim (fun hp ↦ Or.inr (Or.inl fun x hx ↦ hp x (hVW hx)))
      (fun hn ↦ Or.inr (Or.inr fun x hx ↦ hn x (hVW hx)))

private lemma exists_subset_hasUniformStrictSign {B : Type*} {g : B → ℝ} (hg : HasSameSign g)
    (U : Finset B) : ∃ U' ⊆ U, HasUniformStrictSign g U' ∧ U.card ≤ 2 * max U'.card 1 := by
  classical
  let U₀ := U.filter fun x ↦ g x = 0
  let U₁ := U.filter fun x ↦ g x ≠ 0
  have hsum : U₀.card + U₁.card = U.card :=
    Finset.card_filter_add_card_filter_not (fun x ↦ g x = 0) (s := U)
  by_cases hge : U₀.card ≥ U₁.card
  · exact ⟨U₀, Finset.filter_subset _ U, Or.inl fun x hx ↦ (Finset.mem_filter.mp hx).2, by omega⟩
  · refine ⟨U₁, Finset.filter_subset _ U, ?_, by omega⟩
    rcases hasSameSign_iff.mp hg with hnn | hnp
    · exact Or.inr (Or.inl fun x hx ↦ lt_of_le_of_ne (hnn x) (Ne.symm (Finset.mem_filter.mp hx).2))
    · exact Or.inr (Or.inr fun x hx ↦ lt_of_le_of_ne (hnp x) (Finset.mem_filter.mp hx).2)

private lemma card_filter_close_abs_le {B : Type*} [LinearOrder B] {g : B → ℝ}
    (hg : IsExpSeparated g) (r : ℕ) (L : ℝ) (U : Finset B) :
    (U.filter fun x ↦ L < gapFactor r * |g x| ∧ |g x| < gapFactor r * L).card ≤ kGap r := by
  set S := U.filter fun x ↦ L < gapFactor r * |g x| ∧ |g x| < gapFactor r * L
  by_contra hgt
  obtain ⟨W, hWS, hWc⟩ := Finset.exists_subset_card_eq (s := S) (by omega : kGap r + 1 ≤ S.card)
  let b : Fin (kGap r + 1) ↪ B := (W.orderEmbOfFin hWc).toEmbedding
  obtain ⟨i, j, hij⟩ := hg.exists_two_pow_mul_abs_le (by omega : 1 ≤ kGap r + 1) b
  simp only [Nat.add_sub_cancel] at hij
  have hbi : L < gapFactor r * |g (b i)| ∧ |g (b i)| < gapFactor r * L :=
    (Finset.mem_filter.mp (hWS (W.orderEmbOfFin_mem hWc i))).2
  have hbj : L < gapFactor r * |g (b j)| ∧ |g (b j)| < gapFactor r * L :=
    (Finset.mem_filter.mp (hWS (W.orderEmbOfFin_mem hWc j))).2
  have hMpos : 0 < gapFactor r := gapFactor_pos r
  have hgipos : 0 < |g (b i)| := by
    by_contra hgle
    have h0 : |g (b i)| = 0 := le_antisymm (not_lt.mp hgle) (abs_nonneg _)
    rw [h0, mul_zero] at hbi
    have hML : gapFactor r * L ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hMpos.le hbi.1.le
    linarith [abs_nonneg (g (b j)), hbj.2]
  have hsq : gapFactor r ^ 2 * |g (b i)| ≤ (2 : ℝ) ^ kGap r * |g (b i)| :=
    mul_le_mul_of_nonneg_right (gapFactor_sq_le_two_pow r) hgipos.le
  have hlt_sq : |g (b j)| < gapFactor r ^ 2 * |g (b i)| :=
    hbj.2.trans ((mul_lt_mul_of_pos_left hbi.1 hMpos).trans_eq (by ring))
  linarith

private def HasUniformConstGap {B : Type*} (M L : ℝ) (g : B → ℝ) (U : Finset B) : Prop :=
  (∀ x ∈ U, M * |g x| ≤ L) ∨ (∀ x ∈ U, M * L ≤ |g x|)

private lemma HasUniformConstGap.mono {B : Type*} {M L : ℝ} {g : B → ℝ} {V W : Finset B}
    (hVW : V ⊆ W) (hW : HasUniformConstGap M L g W) : HasUniformConstGap M L g V :=
  hW.elim (fun h ↦ Or.inl fun x hx ↦ h x (hVW hx)) (fun h ↦ Or.inr fun x hx ↦ h x (hVW hx))

private lemma exists_subset_hasUniformConstGap {B : Type*} [LinearOrder B] {g : B → ℝ}
    (hg : IsExpSeparated g) (r : ℕ) (L : ℝ) (U : Finset B) :
    ∃ U' ⊆ U, HasUniformConstGap (gapFactor r) L g U' ∧
      U.card ≤ (kGap r + 2) * max U'.card 1 := by
  let Sbad := U.filter fun x ↦ L < gapFactor r * |g x| ∧ |g x| < gapFactor r * L
  have hbad : Sbad.card ≤ kGap r := card_filter_close_abs_le hg r L U
  let Uclean := U \ Sbad
  have hU_le : U.card ≤ Uclean.card + kGap r := by
    have hsub : U ⊆ Uclean ∪ Sbad := fun x hx ↦ by
      by_cases hxS : x ∈ Sbad
      · exact Finset.mem_union_right _ hxS
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxS⟩)
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
  let Ulo := Uclean.filter fun x ↦ gapFactor r * |g x| ≤ L
  let Uhi := Uclean.filter fun x ↦ gapFactor r * L ≤ |g x|
  have hclean_card : Uclean.card ≤ Ulo.card + Uhi.card := by
    refine (Finset.card_le_card fun x hx ↦ ?_).trans (Finset.card_union_le _ _)
    have hxnot : ¬ (L < gapFactor r * |g x| ∧ |g x| < gapFactor r * L) :=
      fun h ↦ (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hx).1, h⟩)
    rcases not_and_or.mp hxnot with hle | hge
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, not_lt.mp hle⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, not_lt.mp hge⟩)
  by_cases hge : Ulo.card ≥ Uhi.card
  · refine ⟨Ulo, (Finset.filter_subset _ Uclean).trans Finset.sdiff_subset,
      Or.inl fun x hx ↦ (Finset.mem_filter.mp hx).2, ?_⟩
    have hm : 1 ≤ max Ulo.card 1 := le_max_right _ _
    have hm' : Ulo.card ≤ max Ulo.card 1 := le_max_left _ _
    nlinarith
  · refine ⟨Uhi, (Finset.filter_subset _ Uclean).trans Finset.sdiff_subset,
      Or.inr fun x hx ↦ (Finset.mem_filter.mp hx).2, ?_⟩
    have hm : 1 ≤ max Uhi.card 1 := le_max_right _ _
    have hm' : Uhi.card ≤ max Uhi.card 1 := le_max_left _ _
    nlinarith

private lemma exists_conflict_free_subset_aux {B : Type*} (k : ℕ) (Conf : B → B → Prop)
    [DecidableRel Conf] (hirrefl : ∀ x : B, ¬ Conf x x) :
    ∀ (n : ℕ) (V : Finset B) (_hV : V.card = n) (_hout : ∀ x ∈ V, (V.filter (Conf x)).card ≤ k),
      ∃ I ⊆ V, (∀ x ∈ I, ∀ y ∈ I, ¬ Conf x y) ∧ V.card ≤ (2 * k + 1) * I.card := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V hVn hout
    rcases eq_or_ne n 0 with rfl | hn0
    · exact ⟨∅, Finset.empty_subset V, by simp, by simp [hVn]⟩
    have hVne : V.Nonempty := Finset.card_pos.mp (by omega)
    have hsum_deg :
        (∑ x ∈ V, (V.filter fun y ↦ Conf x y ∨ Conf y x).card) ≤ ∑ _x ∈ V, (2 * k) := by
      have h1 : (∑ x ∈ V, (V.filter (Conf x)).card) ≤ V.card * k :=
        (Finset.sum_le_sum hout).trans_eq (by simp)
      have hcomm : (∑ x ∈ V, (V.filter fun y ↦ Conf y x).card) =
          ∑ y ∈ V, (V.filter (Conf y)).card := by
        simp only [Finset.card_filter]; exact Finset.sum_comm
      calc ∑ x ∈ V, (V.filter fun y ↦ Conf x y ∨ Conf y x).card
          ≤ ∑ x ∈ V, ((V.filter (Conf x)).card + (V.filter fun y ↦ Conf y x).card) :=
            Finset.sum_le_sum fun x _ ↦ by rw [Finset.filter_or]; exact Finset.card_union_le _ _
        _ = (∑ x ∈ V, (V.filter (Conf x)).card) + ∑ y ∈ V, (V.filter (Conf y)).card := by
            rw [Finset.sum_add_distrib, hcomm]
        _ ≤ V.card * k + V.card * k := Nat.add_le_add h1 h1
        _ = ∑ _x ∈ V, (2 * k) := by simp [Nat.mul_add, two_mul]
    obtain ⟨v, hvV, hv_deg⟩ := Finset.exists_le_of_sum_le hVne hsum_deg
    let Nv := insert v (V.filter fun y ↦ Conf v y ∨ Conf y v)
    have hNv_card : Nv.card ≤ 2 * k + 1 := (Finset.card_insert_le _ _).trans (by omega)
    let V' := V \ Nv
    have hv_not : v ∉ V' := fun hv' ↦ (Finset.mem_sdiff.mp hv').2 (Finset.mem_insert_self v _)
    have hV'_lt : V'.card < n :=
      hVn ▸ Finset.card_lt_card ⟨Finset.sdiff_subset, fun hsub ↦ hv_not (hsub hvV)⟩
    have hV_le : V.card ≤ V'.card + (2 * k + 1) := by
      have hsub : V ⊆ V' ∪ Nv := fun x hx ↦ if hxN : x ∈ Nv then Finset.mem_union_right _ hxN
        else Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxN⟩)
      exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
    obtain ⟨I', hI'V', hI'free, hI'card⟩ := ih V'.card hV'_lt V' rfl fun x hx ↦
      (Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)).trans
        (hout x (Finset.sdiff_subset hx))
    refine ⟨insert v I', Finset.insert_subset_iff.mpr ⟨hvV, hI'V'.trans Finset.sdiff_subset⟩,
      fun x hx y hy hconf ↦ ?_, ?_⟩
    · rcases Finset.mem_insert.mp hx with rfl | hxI' <;>
        rcases Finset.mem_insert.mp hy with rfl | hyI'
      · exact hirrefl _ hconf
      · have hyV' := Finset.mem_sdiff.mp (hI'V' hyI')
        exact hyV'.2 (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hyV'.1, Or.inl hconf⟩))
      · have hxV' := Finset.mem_sdiff.mp (hI'V' hxI')
        exact hxV'.2 (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hxV'.1, Or.inr hconf⟩))
      · exact hI'free x hxI' y hyI' hconf
    · rw [Finset.card_insert_of_notMem fun hvI ↦ hv_not (hI'V' hvI)]
      linarith

private lemma exists_strict_chain_or_antichain_local {B : Type*} [LinearOrder B]
    {R : B → B → Prop} (hlt : ∀ ⦃x y : B⦄, R x y → x < y)
    (htrans : ∀ ⦃x y z : B⦄, R x y → R y z → R x z)
    (a b : ℕ) {U : Finset B} (hU : (a - 1) * (b - 1) + 1 ≤ U.card) :
    (∃ C ⊆ U, C.card = a ∧ ∀ ⦃x y : B⦄, x ∈ C → y ∈ C → x < y → R x y) ∨
      (∃ A ⊆ U, A.card = b ∧ ∀ ⦃x y : B⦄, x ∈ A → y ∈ A → x < y → ¬ R x y) := by
  classical
  induction a generalizing U with
  | zero => exact Or.inl ⟨∅, Finset.empty_subset U, Finset.card_empty, by simp⟩
  | succ a ih =>
    rcases eq_or_ne a 0 with rfl | ha
    · obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
      exact Or.inl ⟨{x}, Finset.singleton_subset_iff.mpr hx, Finset.card_singleton x,
        fun _ _ hu hv huv ↦ by simp_all⟩
    rcases eq_or_ne b 0 with rfl | hb
    · exact Or.inr ⟨∅, Finset.empty_subset U, Finset.card_empty, by simp⟩
    let p : B → Prop := fun x ↦ ∀ y ∈ U, ¬ R x y
    by_cases hM : b ≤ (U.filter p).card
    · obtain ⟨A, hAM, hAc⟩ := Finset.exists_subset_card_eq hM
      exact Or.inr ⟨A, hAM.trans (Finset.filter_subset p U), hAc, fun _ _ hx hy _ ↦
        (Finset.mem_filter.mp (hAM hx)).2 _ (Finset.filter_subset p U (hAM hy))⟩
    · have hcompl : (a - 1) * (b - 1) + 1 ≤ (U.filter fun x ↦ ¬ p x).card := by
        have hsum := Finset.card_filter_add_card_filter_not p (s := U)
        have hmul : (a + 1 - 1) * (b - 1) = (a - 1) * (b - 1) + (b - 1) := by
          simpa [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr ha)] using
            Nat.add_mul (a - 1) 1 (b - 1)
        omega
      rcases ih hcompl with ⟨C, hCU', hCc, hCch⟩ | ⟨A, hAU', hAc, hAanti⟩
      · have hCne : C.Nonempty := Finset.card_pos.mp (by omega)
        set c₁ := C.max' hCne; have hc₁C : c₁ ∈ C := C.max'_mem hCne
        have hc₁_not : ¬ p c₁ := (Finset.mem_filter.mp (hCU' hc₁C)).2
        dsimp only [p] at hc₁_not; push Not at hc₁_not
        rcases hc₁_not with ⟨y, hyU, hRc₁y⟩
        have hc₁y : c₁ < y := hlt hRc₁y
        have hy_not : y ∉ C := fun hyC ↦ (lt_of_le_of_lt (C.le_max' y hyC) hc₁y).false
        refine Or.inl ⟨insert y C,
          Finset.insert_subset_iff.mpr ⟨hyU, hCU'.trans (Finset.filter_subset _ U)⟩,
          by rw [Finset.card_insert_of_notMem hy_not, hCc], fun u v hu hv huv ↦ ?_⟩
        rcases Finset.mem_insert.mp hu with rfl | huC <;>
          rcases Finset.mem_insert.mp hv with rfl | hvC
        · exact huv.false.elim
        · exact absurd (lt_of_le_of_lt (C.le_max' v hvC) hc₁y) (not_lt_of_gt huv)
        · rcases eq_or_lt_of_le (C.le_max' u huC) with hEq | huc₁
          · rw [hEq]; exact hRc₁y
          · exact htrans (hCch huC hc₁C huc₁) hRc₁y
        · exact hCch huC hvC huv
      · exact Or.inr ⟨A, hAU'.trans (Finset.filter_subset _ U), hAc, hAanti⟩

private lemma monotone_or_antitone_abs_of_isWeaklyExponentialSeq {B : Type*} [LinearOrder B]
    {τ : SeqType} {g : B → ℝ} (hg : IsWeaklyExponentialSeq τ g) :
    Monotone (fun y ↦ |g y|) ∨ Antitone (fun y ↦ |g y|) := by
  cases τ with
  | T1 =>
    have hf := isWeaklyExponentialSeq_T1_iff.mp hg
    exact Or.inl fun x y hxy ↦ by
      dsimp only; rw [abs_of_nonneg (hf.nonneg x), abs_of_nonneg (hf.nonneg y)]
      exact hf.monotone hxy
  | T2 =>
    obtain ⟨h0, hs⟩ := isWeaklyExponentialSeq_T2_iff.mp hg
    refine Or.inr fun x y hxy ↦ ?_
    dsimp only; rw [abs_of_nonneg (h0 x), abs_of_nonneg (h0 y)]
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · exact le_rfl
    · linarith [h0 y, hs hlt]
  | T3 =>
    have hf := isWeaklyExponentialSeq_T3_iff.mp hg
    exact Or.inl fun x y hxy ↦ by
      dsimp only; rw [← abs_neg (g x), ← abs_neg (g y), abs_of_nonneg (hf.nonneg x),
        abs_of_nonneg (hf.nonneg y)]
      exact hf.monotone hxy
  | T4 =>
    obtain ⟨h0, hs⟩ := isWeaklyExponentialSeq_T4_iff.mp hg
    refine Or.inr fun x y hxy ↦ ?_
    dsimp only; rw [← abs_neg (g x), ← abs_neg (g y), abs_of_nonneg (h0 x), abs_of_nonneg (h0 y)]
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · exact le_rfl
    · linarith [h0 y, hs hlt]

private def HasUniformPairGap {B : Type*} [LinearOrder B] (M : ℝ) (g₁ g₂ : B → ℝ)
    (U : Finset B) : Prop :=
  (∀ x ∈ U, ∀ y ∈ U, x < y → M * |g₁ x| ≤ |g₂ y|) ∨
    (∀ x ∈ U, ∀ y ∈ U, x < y → M * |g₂ y| ≤ |g₁ x|)

private lemma HasUniformPairGap.mono {B : Type*} [LinearOrder B] {M : ℝ} {g₁ g₂ : B → ℝ}
    {V W : Finset B} (hVW : V ⊆ W) (hW : HasUniformPairGap M g₁ g₂ W) :
    HasUniformPairGap M g₁ g₂ V :=
  hW.elim (fun h ↦ Or.inl fun x hx y hy hxy ↦ h x (hVW hx) y (hVW hy) hxy)
    (fun h ↦ Or.inr fun x hx y hy hxy ↦ h x (hVW hx) y (hVW hy) hxy)

private lemma exists_subset_hasUniformPairGap {B : Type*} [LinearOrder B] {τ₂ : SeqType}
    (g₁ : B → ℝ) {g₂ : B → ℝ} (hg₂ : IsWeaklyExponentialSeq τ₂ g₂) (r : ℕ) (U : Finset B) :
    ∃ U₂ ⊆ U, HasUniformPairGap (gapFactor r) g₁ g₂ U₂ ∧
      U.card ≤ (2 * kGap r + 1) * (max U₂.card 1) ^ 2 := by
  let Conf : B → B → Prop := fun x y ↦
    x < y ∧ |g₁ x| < gapFactor r * |g₂ y| ∧ |g₂ y| < gapFactor r * |g₁ x|
  have hout : ∀ x ∈ U, (U.filter (Conf x)).card ≤ kGap r := fun x _ ↦
    (Finset.card_le_card fun y hy ↦ by
      rcases Finset.mem_filter.mp hy with ⟨hyU, _, h1, h2⟩
      exact Finset.mem_filter.mpr ⟨hyU, h1, h2⟩).trans
      (card_filter_close_abs_le hg₂.isExpSeparated r |g₁ x| U)
  obtain ⟨U₁, hU₁U, hfree, hUcard⟩ :=
    exists_conflict_free_subset_aux (kGap r) Conf (fun _ h ↦ h.1.false) U.card U rfl hout
  have hex_ord : ∃ U₂ ⊆ U₁, U₁.card ≤ U₂.card ^ 2 ∧
      ((∀ x ∈ U₂, ∀ y ∈ U₂, x < y → |g₁ x| ≤ |g₂ y|) ∨
        (∀ x ∈ U₂, ∀ y ∈ U₂, x < y → |g₂ y| ≤ |g₁ x|)) := by
    rcases eq_or_ne U₁.card 0 with h0 | hpos
    · exact ⟨∅, Finset.empty_subset U₁, by simp [h0], Or.inl (by simp)⟩
    have h1 : 1 ≤ U₁.card := Nat.one_le_iff_ne_zero.mpr hpos
    let s := Nat.sqrt (U₁.card - 1); let t := s + 1
    have hMirsky : (t - 1) * (t - 1) + 1 ≤ U₁.card := by
      have := Nat.sqrt_le (U₁.card - 1); dsimp [t, s]; omega
    have ht_sq : U₁.card ≤ t ^ 2 := by
      have h := Nat.lt_succ_sqrt (U₁.card - 1); rw [Nat.succ_eq_add_one] at h
      dsimp [t, s]; rw [sq]; omega
    rcases monotone_or_antitone_abs_of_isWeaklyExponentialSeq hg₂ with hm | ha
    · rcases exists_strict_chain_or_antichain_local (R := fun x y ↦ x < y ∧ |g₁ x| ≤ |g₂ y|)
          (fun _ _ h ↦ h.1) (fun _ _ _ hxy hyz ↦ ⟨hxy.1.trans hyz.1, hxy.2.trans (hm hyz.1.le)⟩)
          t t hMirsky with ⟨C, hC, hCc, hCh⟩ | ⟨A, hA, hAc, hAn⟩
      · exact ⟨C, hC, by rwa [hCc], Or.inl fun x hx y hy hxy ↦ (hCh hx hy hxy).2⟩
      · exact ⟨A, hA, by rwa [hAc], Or.inr fun x hx y hy hxy ↦
          (not_le.mp fun hle ↦ hAn hx hy hxy ⟨hxy, hle⟩).le⟩
    · rcases exists_strict_chain_or_antichain_local (R := fun x y ↦ x < y ∧ |g₂ y| ≤ |g₁ x|)
          (fun _ _ h ↦ h.1) (fun _ _ _ hxy hyz ↦ ⟨hxy.1.trans hyz.1, (ha hyz.1.le).trans hxy.2⟩)
          t t hMirsky with ⟨C, hC, hCc, hCh⟩ | ⟨A, hA, hAc, hAn⟩
      · exact ⟨C, hC, by rwa [hCc], Or.inr fun x hx y hy hxy ↦ (hCh hx hy hxy).2⟩
      · exact ⟨A, hA, by rwa [hAc], Or.inl fun x hx y hy hxy ↦
          (not_le.mp fun hle ↦ hAn hx hy hxy ⟨hxy, hle⟩).le⟩
  obtain ⟨U₂, hU₂U₁, hU₁card, hord⟩ := hex_ord
  have hM4 : (4 : ℝ) ≤ gapFactor r := gapFactor_ge_four r
  have hgap : ∀ x ∈ U₂, ∀ y ∈ U₂, x < y →
      gapFactor r * |g₂ y| ≤ |g₁ x| ∨ gapFactor r * |g₁ x| ≤ |g₂ y| := fun x hx y hy hxy ↦ by
    have hnc : ¬ (|g₁ x| < gapFactor r * |g₂ y| ∧ |g₂ y| < gapFactor r * |g₁ x|) :=
      fun hc ↦ hfree x (hU₂U₁ hx) y (hU₂U₁ hy) ⟨hxy, hc.1, hc.2⟩
    exact (not_and_or.mp hnc).imp not_lt.mp not_lt.mp
  refine ⟨U₂, hU₂U₁.trans hU₁U, ?_, ?_⟩
  · rcases hord with hle | hge
    · refine Or.inl fun x hx y hy hxy ↦ (hgap x hx y hy hxy).elim (fun hrev ↦ ?_) id
      have hle' := hle x hx y hy hxy; have h0 : 0 ≤ |g₂ y| := abs_nonneg _
      have hgy0 : |g₂ y| = 0 := by nlinarith
      have hgx0 : |g₁ x| = 0 := le_antisymm (hle'.trans_eq hgy0) (abs_nonneg _)
      rw [hgx0, hgy0]; simp
    · refine Or.inr fun x hx y hy hxy ↦ (hgap x hx y hy hxy).elim id fun hrev ↦ ?_
      have hge' := hge x hx y hy hxy; have h0 : 0 ≤ |g₁ x| := abs_nonneg _
      have hgx0 : |g₁ x| = 0 := by nlinarith
      have hgy0 : |g₂ y| = 0 := le_antisymm (hge'.trans_eq hgx0) (abs_nonneg _)
      rw [hgx0, hgy0]; simp
  · exact hUcard.trans ((Nat.mul_le_mul_left _ hU₁card).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le_max_left _ _) 2)))

/-! ### Dominant-term constant-sign extraction on ordered `r`-tuples -/

private lemma constant_nonpos_iff_of_stabilized {B : Type*} [LinearOrder B] {r : ℕ}
    (c : ℝ) (g : Fin r → B → ℝ) (T₀ : Finset B)
    (hsign : ∀ i : Fin r, HasUniformStrictSign (g i) T₀)
    (hcgap : ∀ i : Fin r, HasUniformConstGap (gapFactor r) |c| (g i) T₀)
    (hpgap : ∀ i i' : Fin r, i < i' → HasUniformPairGap (gapFactor r) (g i) (g i') T₀)
    (a₁ a₂ : Fin r ↪o T₀) :
    (c + ∑ i : Fin r, g i (a₁ i).1 ≤ 0) ↔ (c + ∑ i : Fin r, g i (a₂ i).1 ≤ 0) := by
  let term : (Fin r ↪o T₀) → Fin (r + 1) → ℝ := fun a α ↦ Fin.cases c (fun i ↦ g i (a i).1) α
  have hsum_eq : ∀ a : Fin r ↪o T₀, (∑ α : Fin (r + 1), term a α) =
      c + ∑ i : Fin r, g i (a i).1 := fun a ↦ Fin.sum_univ_succ (term a)
  rw [← hsum_eq a₁, ← hsum_eq a₂]
  have htsign : ∀ α : Fin (r + 1),
      (∀ a, term a α = 0) ∨ (∀ a, 0 < term a α) ∨ (∀ a, term a α < 0) := by
    refine Fin.cases ?_ fun i ↦ ?_
    · rcases lt_trichotomy c 0 with hneg | rfl | hpos
      · exact Or.inr (Or.inr fun _ ↦ hneg)
      · exact Or.inl fun _ ↦ rfl
      · exact Or.inr (Or.inl fun _ ↦ hpos)
    · exact (hsign i).imp (fun h0 a ↦ h0 (a i).1 (a i).2) fun h ↦
        h.imp (fun hp a ↦ hp (a i).1 (a i).2) (fun hn a ↦ hn (a i).1 (a i).2)
  have htgap : ∀ α β : Fin (r + 1), α ≠ β →
      (∀ a, gapFactor r * |term a β| ≤ |term a α|) ∨
        (∀ a, gapFactor r * |term a α| ≤ |term a β|) := by
    intro α β hne
    induction α using Fin.cases with
    | zero =>
      induction β using Fin.cases with
      | zero => exact absurd rfl hne
      | succ j => exact (hcgap j).imp (fun h a ↦ h (a j).1 (a j).2) (fun h a ↦ h (a j).1 (a j).2)
    | succ i =>
      induction β using Fin.cases with
      | zero => exact (hcgap i).symm.imp (fun h a ↦ h (a i).1 (a i).2) (fun h a ↦ h (a i).1 (a i).2)
      | succ j =>
        have hij_ne : i ≠ j := fun h ↦ hne (congrArg Fin.succ h)
        rcases lt_or_gt_of_ne hij_ne with hij | hji
        · exact (hpgap i j hij).symm.imp
            (fun h a ↦ h (a i).1 (a i).2 (a j).1 (a j).2 (a.strictMono hij))
            (fun h a ↦ h (a i).1 (a i).2 (a j).1 (a j).2 (a.strictMono hij))
        · exact (hpgap j i hji).imp
            (fun h a ↦ h (a j).1 (a j).2 (a i).1 (a i).2 (a.strictMono hji))
            (fun h a ↦ h (a j).1 (a j).2 (a i).1 (a i).2 (a.strictMono hji))
  obtain ⟨α₀, _, hmax⟩ :=
    Finset.exists_max_image Finset.univ (fun α : Fin (r + 1) ↦ |term a₁ α|) Finset.univ_nonempty
  by_cases hzero : term a₁ α₀ = 0
  · have hall0 : ∀ (β : Fin (r + 1)) (a : Fin r ↪o T₀), term a β = 0 := fun β a ↦ by
      have hb₁ : term a₁ β = 0 := abs_eq_zero.mp (le_antisymm
        (by simpa [hzero] using hmax β (Finset.mem_univ β)) (abs_nonneg _))
      rcases htsign β with h0 | hpos | hneg
      · exact h0 a
      · exact absurd (hb₁ ▸ hpos a₁) (lt_irrefl 0)
      · exact absurd (hb₁ ▸ hneg a₁) (lt_irrefl 0)
    simp [hall0]
  · have hα₀_pos : 0 < |term a₁ α₀| := abs_pos.mpr hzero
    have hM4 : (4 : ℝ) ≤ gapFactor r := gapFactor_ge_four r
    have hdom : ∀ (β : Fin (r + 1)), β ≠ α₀ → ∀ a, gapFactor r * |term a β| ≤ |term a α₀| :=
      fun β hβ ↦ (htgap α₀ β hβ.symm).resolve_right fun h2 ↦ by
        have := hmax β (Finset.mem_univ β); have := h2 a₁; nlinarith
    have htail_lt : ∀ a : Fin r ↪o T₀, 0 < |term a α₀| →
        |∑ β ∈ Finset.univ.erase α₀, term a β| < |term a α₀| := fun a hta ↦ by
      have hMpos : 0 < gapFactor r := gapFactor_pos r
      have h2 : gapFactor r * |∑ β ∈ Finset.univ.erase α₀, term a β| ≤
          (r : ℝ) * |term a α₀| := by
        calc gapFactor r * |∑ β ∈ Finset.univ.erase α₀, term a β|
            ≤ gapFactor r * ∑ β ∈ Finset.univ.erase α₀, |term a β| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hMpos.le
          _ = ∑ β ∈ Finset.univ.erase α₀, gapFactor r * |term a β| := Finset.mul_sum _ _ _
          _ ≤ ∑ _β ∈ Finset.univ.erase α₀, |term a α₀| :=
              Finset.sum_le_sum fun β hβ ↦ hdom β (Finset.ne_of_mem_erase hβ) a
          _ = (r : ℝ) * |term a α₀| := by simp
      have h3 : (r : ℝ) * |term a α₀| < gapFactor r * |term a α₀| :=
        mul_lt_mul_of_pos_right (by dsimp [gapFactor]; linarith) hta
      nlinarith
    rcases htsign α₀ with h0 | hpos | hneg
    · exact absurd (h0 a₁) hzero
    · have hsum_pos : ∀ a : Fin r ↪o T₀, 0 < ∑ β : Fin (r + 1), term a β := fun a ↦ by
        have ha := hpos a; have hlt := abs_lt.mp (htail_lt a (abs_pos.mpr ha.ne'))
        rw [abs_of_pos ha] at hlt
        linarith [(Finset.add_sum_erase Finset.univ (term a) (Finset.mem_univ α₀)).symm, hlt.1]
      exact ⟨fun h ↦ absurd h (not_le.mpr (hsum_pos a₁)),
        fun h ↦ absurd h (not_le.mpr (hsum_pos a₂))⟩
    · have hsum_neg : ∀ a : Fin r ↪o T₀, (∑ β : Fin (r + 1), term a β) < 0 := fun a ↦ by
        have ha := hneg a; have hlt := abs_lt.mp (htail_lt a (abs_pos.mpr ha.ne))
        rw [abs_of_neg ha] at hlt
        linarith [(Finset.add_sum_erase Finset.univ (term a) (Finset.mem_univ α₀)).symm, hlt.2]
      exact ⟨fun _ ↦ (hsum_neg a₂).le, fun _ ↦ (hsum_neg a₁).le⟩

/-- Dominant-term constant-sign extraction for shifted sums of unary weakly-exponential sequences:
for every `r, m : ℕ`, there exist polynomial parameters `K ≥ 1` and `E ≥ 1` such that for any
finite linear order `B`, constants `c₀ : Fin m → ℝ`, sequence types `τ : Fin m → Fin r → SeqType`,
and weakly-exponential sequences `σ : Fin m → Fin r → B → ℝ`, there exist `T₀ : Finset B` and
sign indicators `b : Fin m → Bool` with `Fintype.card B ≤ K * (max T₀.card 1) ^ E` such that
`decide (c₀ j + ∑ i : Fin r, σ j i (a i).1 ≤ 0) = b j` for every `j : Fin m` and `a : Fin r ↪o T₀`.
-/
theorem exists_constant_sign_of_weaklyExponential_sum (r m : ℕ) :
    ∃ K E : ℕ, 1 ≤ K ∧ 1 ≤ E ∧
      ∀ (B : Type*) [Fintype B] [LinearOrder B] (c₀ : Fin m → ℝ)
        (τ : Fin m → Fin r → SeqType) (σ : Fin m → Fin r → B → ℝ),
        (∀ j i, IsWeaklyExponentialSeq (τ j i) (σ j i)) →
        ∃ (T₀ : Finset B) (b : Fin m → Bool),
          Fintype.card B ≤ K * (max T₀.card 1) ^ E ∧
          ∀ (j : Fin m) (a : Fin r ↪o T₀),
            decide (c₀ j + ∑ i : Fin r, σ j i (a i).1 ≤ 0) = b j := by
  let K_u0 : ℕ := 2 * (kGap r + 2)
  have hKu0 : 1 ≤ K_u0 := by dsimp [K_u0, kGap]; omega
  let p_u := iterPolyConst K_u0 1 (m * r)
  have hp_u := one_le_iterPolyConst hKu0 le_rfl (m * r)
  let K_p0 : ℕ := 2 * kGap r + 1
  have hKp0 : 1 ≤ K_p0 := by dsimp [K_p0]; omega
  let p_p := iterPolyConst K_p0 2 (m * r * r)
  have hp_p := one_le_iterPolyConst hKp0 (by omega : 1 ≤ 2) (m * r * r)
  refine ⟨p_u.1 * p_p.1 ^ p_u.2, p_p.2 * p_u.2,
    Nat.mul_pos hp_u.1 (Nat.one_le_pow _ _ hp_p.1), Nat.mul_pos hp_p.2 hp_u.2,
    fun B _ _ c₀ τ σ hσ ↦ ?_⟩
  let e1 : Fin m × Fin r ≃ Fin (m * r) := finProdFinEquiv
  let P_u : Fin (m * r) → Finset B → Prop := fun idx V ↦
    let ji := e1.symm idx
    HasUniformStrictSign (σ ji.1 ji.2) V ∧
      HasUniformConstGap (gapFactor r) |c₀ ji.1| (σ ji.1 ji.2) V
  have hstep_u : ∀ (idx : Fin (m * r)) (U : Finset B),
      ∃ U' ⊆ U, P_u idx U' ∧ U.card ≤ K_u0 * (max U'.card 1) ^ 1 := fun idx U ↦ by
    set ji := e1.symm idx
    have hsep := (hσ ji.1 ji.2).isExpSeparated
    obtain ⟨U₁, hU₁U, hs, hc₁⟩ :=
      exists_subset_hasUniformStrictSign (isExpSeparated_iff.mp hsep).1 U
    obtain ⟨U₂, hU₂U₁, hg, hc₂⟩ := exists_subset_hasUniformConstGap hsep r |c₀ ji.1| U₁
    refine ⟨U₂, hU₂U₁.trans hU₁U, ⟨hs.mono hU₂U₁, hg⟩, ?_⟩
    rw [pow_one]
    have hpos : 1 ≤ (kGap r + 2) * max U₂.card 1 := Nat.mul_pos (by dsimp [kGap]; omega) (by omega)
    exact hc₁.trans ((Nat.mul_le_mul_left 2 (max_le hc₂ hpos)).trans_eq (by dsimp [K_u0]; ring))
  obtain ⟨U_u, _, hPU_u, hcard_u⟩ := exists_subset_forall_of_step hKu0 le_rfl (m * r)
    (P := P_u) (fun _ _ _ hVW hW ↦ ⟨hW.1.mono hVW, hW.2.mono hVW⟩) hstep_u Finset.univ
  let e2 : (Fin m × Fin r) × Fin r ≃ Fin (m * r * r) :=
    (Equiv.prodCongrLeft fun _ ↦ e1).trans finProdFinEquiv
  let P_p : Fin (m * r * r) → Finset B → Prop := fun idx V ↦
    let q := e2.symm idx
    q.1.2 < q.2 → HasUniformPairGap (gapFactor r) (σ q.1.1 q.1.2) (σ q.1.1 q.2) V
  have hstep_p : ∀ (idx : Fin (m * r * r)) (U : Finset B),
      ∃ U' ⊆ U, P_p idx U' ∧ U.card ≤ K_p0 * (max U'.card 1) ^ 2 := fun idx U ↦ by
    set q := e2.symm idx
    by_cases hlt : q.1.2 < q.2
    · obtain ⟨U', hU'U, hgap, hcard⟩ :=
        exists_subset_hasUniformPairGap (σ q.1.1 q.1.2) (hσ q.1.1 q.2) r U
      exact ⟨U', hU'U, fun _ ↦ hgap, hcard⟩
    · refine ⟨U, Finset.Subset.rfl, fun h ↦ absurd h hlt, ?_⟩
      exact (le_max_left _ _).trans ((Nat.le_self_pow (by omega) _).trans
        (Nat.le_mul_of_pos_left _ hKp0))
  obtain ⟨T₀, hT₀U, hPT₀, hcard_p⟩ := exists_subset_forall_of_step hKp0 (by omega) (m * r * r)
    (P := P_p) (fun _ _ _ hVW hW hlt ↦ (hW hlt).mono hVW) hstep_p U_u
  have hcard_tot : Fintype.card B ≤ p_u.1 * p_p.1 ^ p_u.2 * (max T₀.card 1) ^ (p_p.2 * p_u.2) := by
    have hpos : 1 ≤ p_p.1 * (max T₀.card 1) ^ p_p.2 :=
      Nat.mul_pos hp_p.1 (Nat.one_le_pow _ _ (by omega))
    calc Fintype.card B = (Finset.univ : Finset B).card := Finset.card_univ.symm
      _ ≤ p_u.1 * (max U_u.card 1) ^ p_u.2 := hcard_u
      _ ≤ p_u.1 * (p_p.1 * (max T₀.card 1) ^ p_p.2) ^ p_u.2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (max_le hcard_p hpos) _)
      _ = p_u.1 * p_p.1 ^ p_u.2 * (max T₀.card 1) ^ (p_p.2 * p_u.2) := by
        rw [mul_pow, ← pow_mul, mul_assoc]
  classical
  let b : Fin m → Bool := fun j ↦
    if hne : Nonempty (Fin r ↪o T₀) then
      decide (c₀ j + ∑ i : Fin r, σ j i (Classical.choice hne i).1 ≤ 0)
    else false
  refine ⟨T₀, b, hcard_tot, fun j a ↦ ?_⟩
  have hne : Nonempty (Fin r ↪o T₀) := ⟨a⟩
  simp only [b, hne, ↓reduceDIte]
  have hsign : ∀ i : Fin r, HasUniformStrictSign (σ j i) T₀ := fun i ↦ by
    have h := (hPU_u (e1 (j, i))).1.mono hT₀U; rwa [Equiv.symm_apply_apply] at h
  have hcgap : ∀ i : Fin r, HasUniformConstGap (gapFactor r) |c₀ j| (σ j i) T₀ := fun i ↦ by
    have h := (hPU_u (e1 (j, i))).2.mono hT₀U; rwa [Equiv.symm_apply_apply] at h
  have hpgap : ∀ i i' : Fin r, i < i' →
      HasUniformPairGap (gapFactor r) (σ j i) (σ j i') T₀ := fun i i' hii' ↦ by
    have hq := hPT₀ (e2 ((j, i), i')); dsimp only [P_p] at hq
    rw [Equiv.symm_apply_apply] at hq; exact hq hii'
  exact decide_eq_decide.mpr
    (constant_nonpos_iff_of_stabilized (c₀ j) (σ j) T₀ hsign hcgap hpgap a (Classical.choice hne))

/-! ### Degree-`1` quasi-algebraic and semilinear Ramsey theorems -/

private lemma isHomogeneous_quasiAlgebraicHypergraph_of_const_sign {A : Type*} [Fintype A]
    [LinearOrder A] {r m : ℕ} (f : Fin m → (Fin r ↪o A) → ℝ) (Γ : (Fin m → Bool) → Bool)
    (S₁ : Finset A) (T₀ : Finset S₁) (b : Fin m → Bool)
    (hb : ∀ (j : Fin m) (a : Fin r ↪o T₀),
      decide (f j ((a.trans (OrderEmbedding.subtype (· ∈ T₀))).trans (finsetSubtypeEmb S₁)) ≤ 0) =
        b j) :
    IsHomogeneous (quasiAlgebraicHypergraph A f Γ)
      (T₀.map (finsetSubtypeEmb S₁).toEmbedding) := by
  let ι : T₀ ↪o A := (OrderEmbedding.subtype (· ∈ T₀)).trans (finsetSubtypeEmb S₁)
  have hmap_eq : T₀.map (finsetSubtypeEmb S₁).toEmbedding = Finset.univ.map ι.toEmbedding := by
    ext x; simp only [Finset.mem_map, Finset.mem_univ, true_and, ι]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ ⟨⟨y, hy⟩, hyx⟩, fun ⟨y, hyx⟩ ↦ ⟨y.1, y.2, hyx⟩⟩
  rw [hmap_eq]
  have hedge_eval : ∀ (e : Finset A) (he : e.card = r),
      e ⊆ Finset.univ.map ι.toEmbedding →
      (fun j ↦ decide (f j (e.orderEmbOfFin he) ≤ 0)) = b := fun e he heT ↦ by
    let e₀ : Finset T₀ := Finset.univ.filter fun u ↦ ι u ∈ e
    have he₀_map : e₀.map ι.toEmbedding = e := by
      ext x; simp only [e₀, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨u, hu, hux⟩ ↦ hux ▸ hu, fun hxe ↦ ?_⟩
      rcases Finset.mem_map.mp (heT hxe) with ⟨u, _, rfl⟩; exact ⟨u, hxe, rfl⟩
    have he₀_card : e₀.card = r := by rw [← Finset.card_map ι.toEmbedding, he₀_map, he]
    let a : Fin r ↪o T₀ := e₀.orderEmbOfFin he₀_card
    have ha_eq : a.trans ι = e.orderEmbOfFin he :=
      Finset.orderEmbOfFin_unique' he fun i ↦ (Finset.mem_filter.mp (e₀.orderEmbOfFin_mem _ i)).2
    ext j; rw [← ha_eq]; exact hb j a
  rcases Bool.eq_false_or_eq_true (Γ b) with hΓt | hΓf
  · refine isHomogeneous_iff.mpr (Or.inl (isClique_iff.mpr fun e he heT ↦ ?_))
    exact mem_edges_quasiAlgebraicHypergraph_iff.mpr ⟨he, by rw [hedge_eval e he heT]; exact hΓt⟩
  · refine isHomogeneous_iff.mpr
      (Or.inr (TauCeti.UniformHypergraph.isStrongIndep_iff.mpr fun e he heT ↦ ?_))
    obtain ⟨he_card, hΓe⟩ := mem_edges_quasiAlgebraicHypergraph_iff.mp he
    rw [hedge_eval e he_card heT, hΓf] at hΓe; exact Bool.false_ne_true hΓe

/-- Single-exponential Ramsey bound for `r`-uniform quasi-algebraic hypergraphs of complexity
`(1, m)`: there exists `C ≥ 1` such that every finite `r`-uniform hypergraph `H` on `W` satisfying
`IsQuasiAlgebraic 1 m H` contains a homogeneous subset `T : Finset W` with
`Fintype.card W ≤ 2 ^ (T.card ^ C)` (and `1 ≤ T.card` whenever `W` is nonempty). -/
theorem exists_isHomogeneous_quasiAlgebraic_one (r m : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧
      ∀ (W : Type*) [Fintype W] (H : TauCeti.UniformHypergraph r W),
        IsQuasiAlgebraic 1 m H →
        ∃ T : Finset W,
          IsHomogeneous H T ∧
          Fintype.card W ≤ 2 ^ (T.card ^ C) ∧
          (1 ≤ Fintype.card W → 1 ≤ T.card) := by
  rcases eq_or_ne r 0 with rfl | hr0
  · exact ⟨1, le_rfl, fun W _ H _ ↦ exists_isHomogeneous_uniform_zero H⟩
  rcases eq_or_ne r 1 with rfl | hr1
  · exact ⟨2, by omega, fun W _ H _ ↦ exists_isHomogeneous_uniform_one H⟩
  have hr2 : 2 ≤ r := by omega
  obtain ⟨C₁, _, hSim⟩ := exists_simultaneous_shiftedExponential (m * r)
  obtain ⟨K₂, E₂, _, _, hDom⟩ := exists_constant_sign_of_weaklyExponential_sum r m
  let C : ℕ := max ((K₂ + E₂) * C₁) (K₂ ^ C₁ + 1)
  refine ⟨C, le_trans (Nat.succ_pos _) (le_max_right _ _), fun W _ H hH ↦ ?_⟩
  obtain ⟨A, hFinA, hOrdA, f, Γ, hf, hIso⟩ := isQuasiAlgebraic_iff.mp hH
  let _ : Fintype A := hFinA; let _ : LinearOrder A := hOrdA
  obtain ⟨φIso⟩ := TauCeti.UniformHypergraph.isIso_iff.mp hIso
  have hcardWA : Fintype.card W = Fintype.card A := Fintype.card_congr φIso.toEquiv
  choose ψ hψ using fun j ↦ exists_unary_sum_of_isDDependent_one (hf j)
  let e1 : Fin m × Fin r ≃ Fin (m * r) := finProdFinEquiv
  obtain ⟨S₁, τFlat, wFlat, hA_le_S₁, _, hS₁_exp⟩ :=
    hSim A (fun p x ↦ ψ (e1.symm p).1 (e1.symm p).2 x)
  let τ : Fin m → Fin r → SeqType := fun j i ↦ τFlat (e1 (j, i))
  let w : Fin m → Fin r → ℝ := fun j i ↦ wFlat (e1 (j, i))
  let σ : Fin m → Fin r → S₁ → ℝ := fun j i x ↦ ψ j i x.1 - w j i
  let c₀ : Fin m → ℝ := fun j ↦ ∑ i : Fin r, w j i
  have hσ_exp : ∀ j i, IsWeaklyExponentialSeq (τ j i) (σ j i) := fun j i ↦ by
    have h := hS₁_exp (e1 (j, i)); rw [Equiv.symm_apply_apply] at h; exact h
  obtain ⟨T₀, b, hS₁_le_T₀, hb_const⟩ := hDom S₁ c₀ τ σ hσ_exp
  rw [Fintype.card_coe S₁] at hS₁_le_T₀
  by_cases hT2 : 2 ≤ T₀.card
  · have hTA_hom : IsHomogeneous (quasiAlgebraicHypergraph A f Γ)
        (T₀.map (finsetSubtypeEmb S₁).toEmbedding) := by
      refine isHomogeneous_quasiAlgebraicHypergraph_of_const_sign f Γ S₁ T₀ b fun j a ↦ ?_
      have hf_eq : f j ((a.trans (OrderEmbedding.subtype (· ∈ T₀))).trans (finsetSubtypeEmb S₁)) =
          c₀ j + ∑ i : Fin r, σ j i (a i).1 := by
        rw [hψ j]; dsimp only [c₀, σ]; rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [RelEmbedding.trans_apply, OrderEmbedding.subtype_apply, finsetSubtypeEmb_apply]
        ring
      rw [hf_eq]; exact hb_const j a
    let T : Finset W :=
      (T₀.map (finsetSubtypeEmb S₁).toEmbedding).map φIso.symm.toEquiv.toEmbedding
    have hT_card : T.card = T₀.card := by simp [T]
    have hS₁_pow : S₁.card ≤ T₀.card ^ (K₂ + E₂) := by
      rw [max_eq_left (by omega)] at hS₁_le_T₀
      exact hS₁_le_T₀.trans ((Nat.mul_le_mul_right _
        (K₂.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hT2 K₂))).trans_eq
        (pow_add T₀.card K₂ E₂).symm)
    have hexp_le : S₁.card ^ C₁ ≤ T₀.card ^ C :=
      (Nat.pow_le_pow_left hS₁_pow C₁).trans ((pow_mul T₀.card (K₂ + E₂) C₁).symm.le.trans
        (Nat.pow_le_pow_right (by omega) (le_max_left _ _)))
    refine ⟨T, (Iso.isHomogeneous_map_iff φIso.symm).mpr hTA_hom, ?_, fun _ ↦ by omega⟩
    rw [hcardWA, hT_card]; exact hA_le_S₁.trans (Nat.pow_le_pow_right (by omega) hexp_le)
  · have hmax1 : max T₀.card 1 = 1 := by omega
    rw [hmax1, one_pow, mul_one] at hS₁_le_T₀
    have hW_small : Fintype.card W ≤ 2 ^ (2 ^ C) := by
      rw [hcardWA]
      exact hA_le_S₁.trans (Nat.pow_le_pow_right (by omega)
        ((Nat.pow_le_pow_left hS₁_le_T₀ C₁).trans
          ((le_trans (Nat.le_succ _) (le_max_right _ _)).trans C.lt_two_pow_self.le)))
    rcases lt_or_ge (Fintype.card W) 2 with hWlt2 | hWge2
    · refine ⟨Finset.univ, isHomogeneous_of_card_le H (by simp; omega), ?_, fun h1 ↦ by simpa⟩
      simp only [Finset.card_univ]
      rcases eq_or_ne (Fintype.card W) 0 with h0 | h1
      · rw [h0]; exact Nat.zero_le _
      · have heq1 : Fintype.card W = 1 := by omega
        rw [heq1, one_pow]; norm_num
    · obtain ⟨T, _, hTc⟩ :=
        Finset.exists_subset_card_eq (s := (Finset.univ : Finset W)) (by simpa using hWge2)
      exact ⟨T, isHomogeneous_of_card_le H (by omega), by rwa [hTc], fun _ ↦ by omega⟩

/-- Single-exponential Jin–Tomon Ramsey bound for `r`-uniform semilinear hypergraphs (description
complexity `(d, 1, m)`), uniformly across ambient dimension `d`: there exists `C ≥ 1` such that
every finite `r`-uniform hypergraph `H` on `W` satisfying `IsSemialgebraicOfComplexity d 1 m H`
contains a homogeneous subset `T : Finset W` with `Fintype.card W ≤ 2 ^ (T.card ^ C)` (and
`1 ≤ T.card` whenever `W` is nonempty). -/
theorem exists_isHomogeneous_semialgebraic_one (r m : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧
      ∀ (d : ℕ) (W : Type*) [Fintype W] (H : TauCeti.UniformHypergraph r W),
        IsSemialgebraicOfComplexity d 1 m H →
        ∃ T : Finset W,
          IsHomogeneous H T ∧
          Fintype.card W ≤ 2 ^ (T.card ^ C) ∧
          (1 ≤ Fintype.card W → 1 ≤ T.card) := by
  rcases eq_or_ne r 0 with rfl | hr0
  · exact ⟨1, le_rfl, fun _ W _ H _ ↦ exists_isHomogeneous_uniform_zero H⟩
  · obtain ⟨C, hC, hQA⟩ := exists_isHomogeneous_quasiAlgebraic_one r m
    exact ⟨C, hC, fun _ W _ H hH ↦ hQA W H (hH.isQuasiAlgebraic (Nat.one_le_iff_ne_zero.mpr hr0))⟩

end Papers.arxiv_2602_18316
