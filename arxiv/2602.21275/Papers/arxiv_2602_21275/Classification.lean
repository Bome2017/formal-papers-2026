module

public import Papers.arxiv_2602_21275.AlgebraicIndependence
public import Papers.arxiv_2602_21275.Collinearity
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Sym.Sym2

import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pair-Point Injectivity, Collinearity Classification, and Sharpness

This module establishes the pair-point injectivity and cardinality lemmas, the five-case
collinearity classification for algebraically independent sequences, the complete triangle-only
characterization of collinear triples, and the rational sharpness counterexample for the
construction of Putterman, Sawhney, and Valiant, *On infinite sets with no $3$ on a line*
(`arXiv:2602.21275`, `CC0 1.0`, `main_single_clean3.tex`).

## Main declarations

* `Papers.«arxiv-2602.21275».pairSym2_injOn_not_isDiag`: injectivity of `pairSym2 t` on
  non-diagonal unordered pairs for `ℚ`-algebraically independent `t`.
* `Papers.«arxiv-2602.21275».pairPoint_eq_pairPoint_iff`: characterization of equality among
  distinct-index pair-points via `Sym2`.
* `Papers.«arxiv-2602.21275».pairPointSet_infinite`: infinitude of `pairPointSet t`.
* `Papers.«arxiv-2602.21275».card_finPairPointSet`,
  `Papers.«arxiv-2602.21275».finPairPointSet_mono`: exact cardinality `N.choose 2` and
  monotonicity of the finite restriction `finPairPointSet t N`.
* `Papers.«arxiv-2602.21275».not_collinear_pairPoint_star`,
  `Papers.«arxiv-2602.21275».not_collinear_pairPoint_path`,
  `Papers.«arxiv-2602.21275».not_collinear_pairPoint_two_one`,
  `Papers.«arxiv-2602.21275».not_collinear_pairPoint_matching`: non-collinearity of the four
  non-triangle configurations.
* `Papers.«arxiv-2602.21275».claim_colinear`: bundled five-case collinearity classification.
* `Papers.«arxiv-2602.21275».collinear_pairSym2_triple_iff`,
  `Papers.«arxiv-2602.21275».exists_triangle_of_collinear_pairSym2_triple`: complete
  triangle-only classification of collinear triples in `pairPointSet t`.
* `Papers.«arxiv-2602.21275».collinear_pairPoint_rational_counterexample`: sharpness witness
  showing algebraic independence cannot be relaxed to injectivity alone.

## Source correspondence

* `main_single_clean3.tex`:
  - Section 2, Claim (`\label{claim:colinear}`, lines 262--308):
    `Papers.«arxiv-2602.21275».pairSym2_injOn_not_isDiag`,
    `Papers.«arxiv-2602.21275».pairPoint_eq_pairPoint_iff`,
    `Papers.«arxiv-2602.21275».pairPointSet_infinite`,
    `Papers.«arxiv-2602.21275».card_finPairPointSet`,
    `Papers.«arxiv-2602.21275».finPairPointSet_mono`,
    `Papers.«arxiv-2602.21275».not_collinear_pairPoint_star`,
    `Papers.«arxiv-2602.21275».not_collinear_pairPoint_path`,
    `Papers.«arxiv-2602.21275».not_collinear_pairPoint_two_one`,
    `Papers.«arxiv-2602.21275».not_collinear_pairPoint_matching`,
    `Papers.«arxiv-2602.21275».claim_colinear`,
    `Papers.«arxiv-2602.21275».collinear_pairSym2_triple_iff`,
    `Papers.«arxiv-2602.21275».exists_triangle_of_collinear_pairSym2_triple`,
    `Papers.«arxiv-2602.21275».collinear_pairPoint_rational_counterexample`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2602_21275

/-! ### Section 1: Injectivity, Infinitude, and Finite Restrictions -/

section InjectivityAndCardinality

/-- Under algebraic independence of `t : ℕ → ℝ`, `pairSym2 t` is injective on non-diagonal
unordered pairs. -/
theorem pairSym2_injOn_not_isDiag {t : ℕ → ℝ} (ht : AlgebraicIndependent ℚ t) :
    Set.InjOn (pairSym2 t) {e : Sym2 ℕ | ¬ e.IsDiag} := by
  intro e₁ _ e₂ _ h
  induction e₁ using Sym2.ind with
  | _ i₁ j₁ =>
    induction e₂ using Sym2.ind with
    | _ i₂ j₂ =>
      have h0 : t i₁ + t j₁ = t i₂ + t j₂ := by
        simpa only [pairSym2_mk, pairPoint_apply_zero] using
          congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h
      exact (add_eq_add_iff_sym2 ht).mp h0

/-- Under algebraic independence of `t : ℕ → ℝ`, two pair-points with distinct-index pairs coincide
iff their unordered pairs agree. -/
theorem pairPoint_eq_pairPoint_iff {t : ℕ → ℝ} (ht : AlgebraicIndependent ℚ t)
    {i₁ j₁ i₂ j₂ : ℕ} (h₁ : i₁ ≠ j₁) (h₂ : i₂ ≠ j₂) :
    pairPoint t i₁ j₁ = pairPoint t i₂ j₂ ↔ s(i₁, j₁) = s(i₂, j₂) := by
  constructor
  · intro h
    have h0 : t i₁ + t j₁ = t i₂ + t j₂ := by
      simpa only [pairPoint_apply_zero] using
        congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h
    exact Sym2.eq_iff.mpr ((add_eq_add_iff ht h₁ h₂).mp h0)
  · intro h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact pairPoint_symm t _ _

/-- Under algebraic independence of `t : ℕ → ℝ`, `pairPointSet t` is infinite. -/
theorem pairPointSet_infinite {t : ℕ → ℝ} (ht : AlgebraicIndependent ℚ t) :
    (pairPointSet t).Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ pairPoint t 0 (n + 1)) ?_ ?_
  · intro a b hab
    have hsym := (pairPoint_eq_pairPoint_iff ht (Nat.zero_ne_add_one a)
      (Nat.zero_ne_add_one b)).mp hab
    rw [Sym2.eq_iff] at hsym
    rcases hsym with ⟨_, h⟩ | ⟨h, _⟩
    · exact Nat.succ.inj h
    · exact absurd h.symm (Nat.succ_ne_zero b)
  · intro n
    exact pairPoint_mem_pairPointSet_of_ne t (Nat.zero_ne_add_one n)

private lemma card_filter_offDiag_lt (N : ℕ) :
    ({p ∈ (Finset.range N).offDiag | p.1 < p.2}).card = N.choose 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hsplit : {p ∈ (Finset.range (N + 1)).offDiag | p.1 < p.2} =
        {p ∈ (Finset.range N).offDiag | p.1 < p.2} ∪
          (Finset.range N).map ⟨fun i ↦ (i, N), fun _ _ h ↦ (Prod.mk.inj h).1⟩ := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_range, Finset.mem_union,
        Finset.mem_map]
      constructor
      · rintro ⟨⟨_, hb, _⟩, hab⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hbN | rfl
        · exact Or.inl ⟨⟨hab.trans hbN, hbN, hab.ne⟩, hab⟩
        · exact Or.inr ⟨a, hab, rfl⟩
      · rintro (⟨⟨ha, hb, _⟩, hab⟩ | ⟨i, hi, himk⟩)
        · exact ⟨⟨Nat.lt_succ_of_lt ha, Nat.lt_succ_of_lt hb, hab.ne⟩, hab⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj himk
          exact ⟨⟨Nat.lt_succ_of_lt hi, Nat.lt_succ_self N, hi.ne⟩, hi⟩
    have hdisj : Disjoint {p ∈ (Finset.range N).offDiag | p.1 < p.2}
        ((Finset.range N).map ⟨fun i ↦ (i, N), fun _ _ h ↦ (Prod.mk.inj h).1⟩) := by
      rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ h₁ h₂
      simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_range] at h₁
      simp only [Finset.mem_map] at h₂
      obtain ⟨_, _, hmk⟩ := h₂
      have hb : b = N := (Prod.mk.inj hmk).2.symm
      rw [hb] at h₁
      exact Nat.lt_irrefl N h₁.1.2.1
    rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_range, ih,
      Nat.choose_succ_succ, Nat.choose_one_right]
    ring

/-- Under algebraic independence of `t : ℕ → ℝ`, `finPairPointSet t N` has exact cardinality
`N.choose 2`. -/
theorem card_finPairPointSet {t : ℕ → ℝ} (ht : AlgebraicIndependent ℚ t) (N : ℕ) :
    (finPairPointSet t N).card = N.choose 2 := by
  classical
  rw [finPairPointSet_def, Finset.card_image_of_injOn]
  · exact card_filter_offDiag_lt N
  · intro p hp q hq hpq
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_offDiag] at hp hq
    have hsym := (pairPoint_eq_pairPoint_iff ht hp.2.ne hq.2.ne).mp hpq
    rw [Sym2.eq_iff] at hsym
    rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · omega

/-- The finite restriction `finPairPointSet t` is monotone in `N`. -/
theorem finPairPointSet_mono {t : ℕ → ℝ} {M N : ℕ} (hMN : M ≤ N) :
    finPairPointSet t M ⊆ finPairPointSet t N := by
  classical
  intro x hx
  rw [finPairPointSet_def, Finset.mem_image] at hx ⊢
  obtain ⟨⟨i, j⟩, hij, rfl⟩ := hx
  simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_range] at hij ⊢
  exact ⟨⟨i, j⟩, ⟨⟨hij.1.1.trans_le hMN, hij.1.2.1.trans_le hMN, hij.1.2.2⟩, hij.2⟩, rfl⟩

end InjectivityAndCardinality

/-! ### Section 2: Collinearity Classification and Sharpness Counterexample -/

section Classification

private lemma not_collinear_pairPoint_of_eval {t : ℕ → ℝ} (ht : AlgebraicIndependent ℚ t)
    {L : List ℕ} (hL : L.Nodup) {a b c d e f : Fin L.length}
    (w : Fin L.length → ℚ)
    (hw : ((w c + w d) - (w a + w b)) *
        ((w e ^ 2 + w e * w f + w f ^ 2) - (w a ^ 2 + w a * w b + w b ^ 2)) -
      ((w c ^ 2 + w c * w d + w d ^ 2) - (w a ^ 2 + w a * w b + w b ^ 2)) *
        ((w e + w f) - (w a + w b)) ≠ 0) :
    ¬ Collinear ℝ ({pairPoint t L[a.1] L[b.1], pairPoint t L[c.1] L[d.1],
      pairPoint t L[e.1] L[f.1]} : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro hcol
  rw [collinear_triple_iff_det_eq_zero, collinearDetMatrix_det_eq] at hcol
  simp only [pairPoint_apply_zero, pairPoint_apply_one] at hcol
  let v : Fin L.length → ℕ := fun i ↦ L[i.1]
  have hv : Function.Injective v := List.nodup_iff_injective_getElem.mp hL
  let x1 : MvPolynomial (Fin L.length) ℚ := MvPolynomial.X a + MvPolynomial.X b
  let y1 : MvPolynomial (Fin L.length) ℚ :=
    MvPolynomial.X a ^ 2 + MvPolynomial.X a * MvPolynomial.X b + MvPolynomial.X b ^ 2
  let x2 : MvPolynomial (Fin L.length) ℚ := MvPolynomial.X c + MvPolynomial.X d
  let y2 : MvPolynomial (Fin L.length) ℚ :=
    MvPolynomial.X c ^ 2 + MvPolynomial.X c * MvPolynomial.X d + MvPolynomial.X d ^ 2
  let x3 : MvPolynomial (Fin L.length) ℚ := MvPolynomial.X e + MvPolynomial.X f
  let y3 : MvPolynomial (Fin L.length) ℚ :=
    MvPolynomial.X e ^ 2 + MvPolynomial.X e * MvPolynomial.X f + MvPolynomial.X f ^ 2
  let P : MvPolynomial (Fin L.length) ℚ := (x2 - x1) * (y3 - y1) - (y2 - y1) * (x3 - x1)
  have hP0 : MvPolynomial.aeval (t ∘ v) P = 0 := by
    simpa only [P, x1, y1, x2, y2, x3, y3, v, Function.comp_apply, map_sub, map_mul, map_add,
      map_pow, MvPolynomial.aeval_X] using hcol
  have hwP : MvPolynomial.aeval w P ≠ 0 := by
    simpa only [P, x1, y1, x2, y2, x3, y3, map_sub, map_mul, map_add, map_pow,
      MvPolynomial.aeval_X] using hw
  exact aeval_ne_zero_of_rat_witness (ht.comp v hv) w hwP hP0

/-- Star configuration: three pair-points `P_{i,j}, P_{i,k}, P_{i,l}` sharing one vertex are not
collinear when `t : ℕ → ℝ` is algebraically independent over `ℚ` and `i, j, k, l` are distinct. -/
theorem not_collinear_pairPoint_star {t : ℕ → ℝ} (ht : AlgebraicIndependent ℚ t)
    {i j k l : ℕ} (hnd : [i, j, k, l].Nodup) :
    ¬ Collinear ℝ ({pairPoint t i j, pairPoint t i k, pairPoint t i l} :
      Set (EuclideanSpace ℝ (Fin 2))) :=
  not_collinear_pairPoint_of_eval ht hnd (a := 0) (b := 1) (c := 0) (d := 2) (e := 0) (f := 3)
    ![0, 0, 1, 2] (by norm_num)

/-- Path configuration: three pair-points `P_{i,j}, P_{j,k}, P_{k,l}` forming a `3`-edge path are
not collinear when `t : ℕ → ℝ` is algebraically independent over `ℚ` and `i, j, k, l` are
distinct. -/
theorem not_collinear_pairPoint_path {t : ℕ → ℝ} (ht : AlgebraicIndependent ℚ t)
    {i j k l : ℕ} (hnd : [i, j, k, l].Nodup) :
    ¬ Collinear ℝ ({pairPoint t i j, pairPoint t j k, pairPoint t k l} :
      Set (EuclideanSpace ℝ (Fin 2))) :=
  not_collinear_pairPoint_of_eval ht hnd (a := 0) (b := 1) (c := 1) (d := 2) (e := 2) (f := 3)
    ![0, 0, 1, 2] (by norm_num)

/-- Two-plus-one configuration: three pair-points `P_{i,j}, P_{i,k}, P_{l,m}` with one shared
vertex and a disjoint edge are not collinear when `t : ℕ → ℝ` is algebraically independent over `ℚ`
and `i, j, k, l, m` are distinct. -/
theorem not_collinear_pairPoint_two_one {t : ℕ → ℝ} (ht : AlgebraicIndependent ℚ t)
    {i j k l m : ℕ} (hnd : [i, j, k, l, m].Nodup) :
    ¬ Collinear ℝ ({pairPoint t i j, pairPoint t i k, pairPoint t l m} :
      Set (EuclideanSpace ℝ (Fin 2))) :=
  not_collinear_pairPoint_of_eval ht hnd (a := 0) (b := 1) (c := 0) (d := 2) (e := 3) (f := 4)
    ![0, 0, 1, 0, 2] (by norm_num)

/-- Matching configuration: three pair-points `P_{i,j}, P_{k,l}, P_{m,n}` on pairwise disjoint
index pairs are not collinear when `t : ℕ → ℝ` is algebraically independent over `ℚ` and
`i, j, k, l, m, n` are distinct. -/
theorem not_collinear_pairPoint_matching {t : ℕ → ℝ} (ht : AlgebraicIndependent ℚ t)
    {i j k l m n : ℕ} (hnd : [i, j, k, l, m, n].Nodup) :
    ¬ Collinear ℝ ({pairPoint t i j, pairPoint t k l, pairPoint t m n} :
      Set (EuclideanSpace ℝ (Fin 2))) :=
  not_collinear_pairPoint_of_eval ht hnd (a := 0) (b := 1) (c := 2) (d := 3) (e := 4) (f := 5)
    ![0, 0, 1, 0, 2, 0] (by norm_num)

/-- Bundled collinearity classification for six pairwise distinct indices `i, j, k, l, m, n`: the
triangle `{P_{i,j}, P_{j,k}, P_{i,k}}` is collinear, while the star, path, two-plus-one, and
matching configurations are not collinear when `t : ℕ → ℝ` is algebraically independent over `ℚ`.
-/
theorem claim_colinear {t : ℕ → ℝ} (ht : AlgebraicIndependent ℚ t)
    {i j k l m n : ℕ} (hnd : [i, j, k, l, m, n].Nodup) :
    Collinear ℝ ({pairPoint t i j, pairPoint t j k, pairPoint t i k} :
      Set (EuclideanSpace ℝ (Fin 2))) ∧
    ¬ Collinear ℝ ({pairPoint t i j, pairPoint t i k, pairPoint t i l} :
      Set (EuclideanSpace ℝ (Fin 2))) ∧
    ¬ Collinear ℝ ({pairPoint t i j, pairPoint t j k, pairPoint t k l} :
      Set (EuclideanSpace ℝ (Fin 2))) ∧
    ¬ Collinear ℝ ({pairPoint t i j, pairPoint t i k, pairPoint t l m} :
      Set (EuclideanSpace ℝ (Fin 2))) ∧
    ¬ Collinear ℝ ({pairPoint t i j, pairPoint t k l, pairPoint t m n} :
      Set (EuclideanSpace ℝ (Fin 2))) := by
  have hnd4 : [i, j, k, l].Nodup := hnd.sublist (by simp)
  have hnd5 : [i, j, k, l, m].Nodup := hnd.sublist (by simp)
  exact ⟨collinear_pairPoint_triangle t i j k,
    not_collinear_pairPoint_star ht hnd4,
    not_collinear_pairPoint_path ht hnd4,
    not_collinear_pairPoint_two_one ht hnd5,
    not_collinear_pairPoint_matching ht hnd⟩

private lemma sym2_mem_triangle_of_toFinset_subset {e : Sym2 ℕ} (he : ¬ e.IsDiag)
    {i j k : ℕ} (hsub : e.toFinset ⊆ {i, j, k}) :
    e ∈ ({s(i, j), s(j, k), s(i, k)} : Finset (Sym2 ℕ)) := by
  induction e using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using he
    have ha : a ∈ ({i, j, k} : Finset ℕ) := hsub (by simp [Sym2.toFinset_mk_eq])
    have hb : b ∈ ({i, j, k} : Finset ℕ) := hsub (by simp [Sym2.toFinset_mk_eq])
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb ⊢
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact absurd rfl hab
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl Sym2.eq_swap
    · exact absurd rfl hab
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr Sym2.eq_swap)
    · exact Or.inr (Or.inl Sym2.eq_swap)
    · exact absurd rfl hab

private lemma not_collinear_of_shared_vertex {t : ℕ → ℝ} (ht : AlgebraicIndependent ℚ t)
    {e₁ e₂ e₃ : Sym2 ℕ} (hd₁ : ¬ e₁.IsDiag) (hd₂ : ¬ e₂.IsDiag) (hd₃ : ¬ e₃.IsDiag)
    (h₁₂ : e₁ ≠ e₂)
    (hcard : (e₁.toFinset ∪ e₂.toFinset ∪ e₃.toFinset).card ≠ 3)
    {i : ℕ} (hi₁ : i ∈ e₁) (hi₂ : i ∈ e₂) :
    ¬ Collinear ℝ ({pairSym2 t e₁, pairSym2 t e₂, pairSym2 t e₃} :
      Set (EuclideanSpace ℝ (Fin 2))) := by
  let j := Sym2.Mem.other hi₁
  let k := Sym2.Mem.other hi₂
  have hji : j ≠ i := Sym2.other_ne hd₁ hi₁
  have hki : k ≠ i := Sym2.other_ne hd₂ hi₂
  have he₁ : s(i, j) = e₁ := Sym2.other_spec hi₁
  have he₂ : s(i, k) = e₂ := Sym2.other_spec hi₂
  have hjk : j ≠ k := by
    intro h
    apply h₁₂
    rw [← he₁, ← he₂, h]
  have hunion12 : e₁.toFinset ∪ e₂.toFinset = {i, j, k} := by
    rw [← he₁, ← he₂, Sym2.toFinset_mk_eq, Sym2.toFinset_mk_eq]
    ext x
    simp
  have hnot_sub : ¬ e₃.toFinset ⊆ {i, j, k} := by
    intro hsub
    apply hcard
    have heq : e₁.toFinset ∪ e₂.toFinset ∪ e₃.toFinset = {i, j, k} := by
      rw [hunion12]
      exact Finset.union_eq_left.mpr hsub
    rw [heq]
    exact Finset.card_eq_three.mpr ⟨i, j, k, hji.symm, hki.symm, hjk, rfl⟩
  obtain ⟨l, hl_mem, hl_not⟩ := Finset.not_subset.mp hnot_sub
  have hl₃ : l ∈ e₃ := Sym2.mem_toFinset.mp hl_mem
  let m := Sym2.Mem.other hl₃
  have hml : m ≠ l := Sym2.other_ne hd₃ hl₃
  have he₃ : s(l, m) = e₃ := Sym2.other_spec hl₃
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl_not
  rcases hl_not with ⟨hli, hlj, hlk⟩
  have he₁_pt : pairSym2 t e₁ = pairPoint t i j := by rw [← he₁, pairSym2_mk]
  have he₂_pt : pairSym2 t e₂ = pairPoint t i k := by rw [← he₂, pairSym2_mk]
  have he₃_pt : pairSym2 t e₃ = pairPoint t l m := by rw [← he₃, pairSym2_mk]
  rw [he₁_pt, he₂_pt, he₃_pt]
  by_cases hmi : m = i
  · have hnd4 : [i, j, k, l].Nodup := by
      simp [hji.symm, hki.symm, Ne.symm hli, hjk, Ne.symm hlj, Ne.symm hlk]
    rw [hmi, pairPoint_symm t l i]
    exact not_collinear_pairPoint_star ht hnd4
  · by_cases hmj : m = j
    · have hnd4 : [k, i, j, l].Nodup := by
        simp [hki, hjk.symm, Ne.symm hlk, hji.symm, Ne.symm hli, Ne.symm hlj]
      have hset : ({pairPoint t i j, pairPoint t i k, pairPoint t l j} :
            Set (EuclideanSpace ℝ (Fin 2))) =
          {pairPoint t k i, pairPoint t i j, pairPoint t j l} := by
        rw [pairPoint_symm t k i, pairPoint_symm t l j]
        ext x
        simp [or_comm, or_left_comm]
      rw [hmj, hset]
      exact not_collinear_pairPoint_path ht hnd4
    · by_cases hmk : m = k
      · have hnd4 : [j, i, k, l].Nodup := by
          simp [hji, hjk, Ne.symm hlj, hki.symm, Ne.symm hli, Ne.symm hlk]
        have hset : ({pairPoint t i j, pairPoint t i k, pairPoint t l k} :
              Set (EuclideanSpace ℝ (Fin 2))) =
            {pairPoint t j i, pairPoint t i k, pairPoint t k l} := by
          rw [pairPoint_symm t j i, pairPoint_symm t l k]
        rw [hmk, hset]
        exact not_collinear_pairPoint_path ht hnd4
      · have hnd5 : [i, j, k, l, m].Nodup := by
          simp [hji.symm, hki.symm, Ne.symm hli, Ne.symm hmi, hjk, Ne.symm hlj, Ne.symm hmj,
            Ne.symm hlk, Ne.symm hmk, hml.symm]
        exact not_collinear_pairPoint_two_one ht hnd5

/-- Complete triangle-only classification: for algebraically independent `t : ℕ → ℝ` and pairwise
distinct non-diagonal unordered pairs `e₁, e₂, e₃ : Sym2 ℕ`, the points `pairSym2 t e₁`,
`pairSym2 t e₂`, `pairSym2 t e₃` are collinear iff their underlying vertex union has cardinality
`3`. -/
theorem collinear_pairSym2_triple_iff {t : ℕ → ℝ} (ht : AlgebraicIndependent ℚ t)
    {e₁ e₂ e₃ : Sym2 ℕ} (hd₁ : ¬ e₁.IsDiag) (hd₂ : ¬ e₂.IsDiag) (hd₃ : ¬ e₃.IsDiag)
    (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃) :
    Collinear ℝ ({pairSym2 t e₁, pairSym2 t e₂, pairSym2 t e₃} :
      Set (EuclideanSpace ℝ (Fin 2))) ↔
      (e₁.toFinset ∪ e₂.toFinset ∪ e₃.toFinset).card = 3 := by
  constructor
  · intro hcol
    by_contra hcard
    by_cases h12d : ¬ Disjoint e₁.toFinset e₂.toFinset
    · obtain ⟨i, hi₁, hi₂⟩ := Finset.not_disjoint_iff.mp h12d
      exact not_collinear_of_shared_vertex ht hd₁ hd₂ hd₃ h₁₂ hcard
        (Sym2.mem_toFinset.mp hi₁) (Sym2.mem_toFinset.mp hi₂) hcol
    · push Not at h12d
      by_cases h13d : ¬ Disjoint e₁.toFinset e₃.toFinset
      · obtain ⟨i, hi₁, hi₃⟩ := Finset.not_disjoint_iff.mp h13d
        have hcard' : (e₁.toFinset ∪ e₃.toFinset ∪ e₂.toFinset).card ≠ 3 := by
          rwa [Finset.union_right_comm]
        have hcol' : Collinear ℝ ({pairSym2 t e₁, pairSym2 t e₃, pairSym2 t e₂} :
            Set (EuclideanSpace ℝ (Fin 2))) := by
          simpa only [Set.pair_comm] using hcol
        exact not_collinear_of_shared_vertex ht hd₁ hd₃ hd₂ h₁₃ hcard'
          (Sym2.mem_toFinset.mp hi₁) (Sym2.mem_toFinset.mp hi₃) hcol'
      · push Not at h13d
        by_cases h23d : ¬ Disjoint e₂.toFinset e₃.toFinset
        · obtain ⟨i, hi₂, hi₃⟩ := Finset.not_disjoint_iff.mp h23d
          have hcard' : (e₂.toFinset ∪ e₃.toFinset ∪ e₁.toFinset).card ≠ 3 := by
            simpa only [Finset.union_comm, Finset.union_assoc] using hcard
          have hcol' : Collinear ℝ ({pairSym2 t e₂, pairSym2 t e₃, pairSym2 t e₁} :
              Set (EuclideanSpace ℝ (Fin 2))) := by
            have hset : ({pairSym2 t e₁, pairSym2 t e₂, pairSym2 t e₃} :
                  Set (EuclideanSpace ℝ (Fin 2))) =
                {pairSym2 t e₂, pairSym2 t e₃, pairSym2 t e₁} := by
              ext x; simp [or_comm, or_left_comm]
            rwa [← hset]
          exact not_collinear_of_shared_vertex ht hd₂ hd₃ hd₁ h₂₃ hcard'
            (Sym2.mem_toFinset.mp hi₂) (Sym2.mem_toFinset.mp hi₃) hcol'
        · push Not at h23d
          induction e₁ using Sym2.ind with
          | _ i j =>
            induction e₂ using Sym2.ind with
            | _ k l =>
              induction e₃ using Sym2.ind with
              | _ m n =>
                have hij : i ≠ j := by simpa [Sym2.mk_isDiag_iff] using hd₁
                have hkl : k ≠ l := by simpa [Sym2.mk_isDiag_iff] using hd₂
                have hmn : m ≠ n := by simpa [Sym2.mk_isDiag_iff] using hd₃
                rw [Sym2.toFinset_mk_eq, Sym2.toFinset_mk_eq] at h12d h13d h23d
                have hne_of : ∀ {s t : Finset ℕ} {x y : ℕ},
                    Disjoint s t → x ∈ s → y ∈ t → x ≠ y :=
                  fun hd hx hy h ↦ Finset.disjoint_left.mp hd hx (h ▸ hy)
                have hnd6 : [i, j, k, l, m, n].Nodup := by
                  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
                    List.nodup_nil, not_false_eq_true, and_true]
                  refine ⟨⟨hij, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨hkl, ?_, ?_⟩, ⟨?_, ?_⟩, hmn⟩ <;>
                    solve
                    | apply hne_of h12d <;> simp
                    | apply hne_of h13d <;> simp
                    | apply hne_of h23d <;> simp
                simp only [pairSym2_mk] at hcol
                exact not_collinear_pairPoint_matching ht hnd6 hcol
  · intro hcard
    obtain ⟨i, j, k, hij, hik, hjk, hV⟩ := Finset.card_eq_three.mp hcard
    have hs₁ : e₁.toFinset ⊆ {i, j, k} := by
      rw [← hV]; exact Finset.subset_union_left.trans Finset.subset_union_left
    have hs₂ : e₂.toFinset ⊆ {i, j, k} := by
      rw [← hV]; exact Finset.subset_union_right.trans Finset.subset_union_left
    have hs₃ : e₃.toFinset ⊆ {i, j, k} := by
      rw [← hV]; exact Finset.subset_union_right
    have hm₁ := sym2_mem_triangle_of_toFinset_subset hd₁ hs₁
    have hm₂ := sym2_mem_triangle_of_toFinset_subset hd₂ hs₂
    have hm₃ := sym2_mem_triangle_of_toFinset_subset hd₃ hs₃
    have hsub : ({pairSym2 t e₁, pairSym2 t e₂, pairSym2 t e₃} :
          Set (EuclideanSpace ℝ (Fin 2))) ⊆
        {pairPoint t i j, pairPoint t j k, pairPoint t i k} := by
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp ⊢
      rcases hp with rfl | rfl | rfl
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hm₁
        rcases hm₁ with rfl | rfl | rfl <;> simp
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hm₂
        rcases hm₂ with rfl | rfl | rfl <;> simp
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hm₃
        rcases hm₃ with rfl | rfl | rfl <;> simp
    exact (collinear_pairPoint_triangle t i j k).subset hsub

/-- Any collinear triple of distinct non-diagonal `Sym2 ℕ` pair-points under an algebraically
independent sequence `t : ℕ → ℝ` comes from the three edges of a triangle `{i, j, k}`. -/
theorem exists_triangle_of_collinear_pairSym2_triple {t : ℕ → ℝ} (ht : AlgebraicIndependent ℚ t)
    {e₁ e₂ e₃ : Sym2 ℕ} (hd₁ : ¬ e₁.IsDiag) (hd₂ : ¬ e₂.IsDiag) (hd₃ : ¬ e₃.IsDiag)
    (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃)
    (hcol : Collinear ℝ ({pairSym2 t e₁, pairSym2 t e₂, pairSym2 t e₃} :
      Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ i j k : ℕ, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧
      e₁ ∈ ({s(i, j), s(j, k), s(i, k)} : Finset (Sym2 ℕ)) ∧
      e₂ ∈ ({s(i, j), s(j, k), s(i, k)} : Finset (Sym2 ℕ)) ∧
      e₃ ∈ ({s(i, j), s(j, k), s(i, k)} : Finset (Sym2 ℕ)) := by
  have hcard : (e₁.toFinset ∪ e₂.toFinset ∪ e₃.toFinset).card = 3 :=
    (collinear_pairSym2_triple_iff ht hd₁ hd₂ hd₃ h₁₂ h₁₃ h₂₃).mp hcol
  obtain ⟨i, j, k, hij, hik, hjk, hV⟩ := Finset.card_eq_three.mp hcard
  refine ⟨i, j, k, hij, hjk, hik, ?_, ?_, ?_⟩
  · refine sym2_mem_triangle_of_toFinset_subset hd₁ ?_
    rw [← hV]; exact Finset.subset_union_left.trans Finset.subset_union_left
  · refine sym2_mem_triangle_of_toFinset_subset hd₂ ?_
    rw [← hV]; exact Finset.subset_union_right.trans Finset.subset_union_left
  · refine sym2_mem_triangle_of_toFinset_subset hd₃ ?_
    rw [← hV]; exact Finset.subset_union_right

/-- Sharpness of the algebraic-independence hypothesis: for the injective rational sequence
extending `![0, 1, 3, -1/3, 8/3]`, the two-plus-one triple `P_{0,1}, P_{0,2}, P_{3,4}` is
collinear. -/
theorem collinear_pairPoint_rational_counterexample :
    ∃ tBad : ℕ → ℝ, Function.Injective tBad ∧
      Collinear ℝ ({pairPoint tBad 0 1, pairPoint tBad 0 2, pairPoint tBad 3 4} :
        Set (EuclideanSpace ℝ (Fin 2))) := by
  let tBad : ℕ → ℝ := fun n ↦ match n with
    | 0 => 0
    | 1 => 1
    | 2 => 3
    | 3 => -1 / 3
    | 4 => 8 / 3
    | n => (n : ℝ)
  have ht_le : ∀ n < 5, tBad n ≤ 3 := by
    intro n hn
    rcases n with _ | _ | _ | _ | _ | n <;> simp [tBad] <;> norm_num
    omega
  have ht_eq : ∀ n, 5 ≤ n → tBad n = (n : ℝ) := by
    intro n hn
    rcases n with _ | _ | _ | _ | _ | n
    all_goals first | rfl | omega
  refine ⟨tBad, ?_, ?_⟩
  · intro a b hab
    by_cases ha : a < 5 <;> by_cases hb : b < 5
    · rcases a with _ | _ | _ | _ | _ | a <;>
        rcases b with _ | _ | _ | _ | _ | b <;>
        simp only [tBad] at hab <;>
        first | rfl | omega | norm_num at hab
    · have h1 := ht_le a ha
      have h2 := ht_eq b (Nat.le_of_not_lt hb)
      have hb5 : (5 : ℝ) ≤ (b : ℝ) := by exact_mod_cast Nat.le_of_not_lt hb
      linarith
    · have h1 := ht_eq a (Nat.le_of_not_lt ha)
      have h2 := ht_le b hb
      have ha5 : (5 : ℝ) ≤ (a : ℝ) := by exact_mod_cast Nat.le_of_not_lt ha
      linarith
    · rw [ht_eq a (Nat.le_of_not_lt ha), ht_eq b (Nat.le_of_not_lt hb)] at hab
      exact Nat.cast_injective hab
  · rw [collinear_triple_iff_det_eq_zero, collinearDetMatrix_det_eq]
    simp only [pairPoint_apply_zero, pairPoint_apply_one, tBad]
    norm_num

end Classification

end Papers.arxiv_2602_21275
