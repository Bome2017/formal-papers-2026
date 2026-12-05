module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthieu Fradelizi, Auttawich Manui,
   Cheikh Saliou Ndiaye, and Artem Zvavitch, "Volume and Projection Inequalities II: Determinants
   and $L_p$-Sums", arXiv:2608.24081, https://arxiv.org/abs/2608.24081. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2608_24081.DeterminantDefs

import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Determinant-Power Problem Statements and Dimension-Lifting Lemmas

This module states the strong and weak determinant-power questions (`ques:p-determinant`,
`ques:p-determinant-weak`) and proves the basis-vector dimension-lifting identities used in
Sections 3.1 and 3.3 of *Volume and Projection Inequalities II: Determinants and $L_p$-Sums*
(`arXiv:2608.24081`):

1. **Question predicates (`StrongDeterminantQuestion`, `WeakDeterminantQuestion`)**: exact formal
   statements of Questions C and D from Section 1.2.
2. **Coordinate-extension identities (`embedLast`, `basisLast`, `insert_one_basisLast_num_den`,
   `insert_two_basisLast_num_den`, `map_embedding_num_den`)**: embedding vectors of $\mathbb{R}^d$
   into $\mathbb{R}^{d+1} = \mathbb{R}^d \times \mathbb{R}$ and inserting one or two copies of the
   new coordinate vector $e_{d+1}$ preserves (or doubles) numerator and denominator minor-power
   sums.

3. **Combinatorial index-set helpers (`pairFin_inj`, `orderEmbOfFin_pair`, `tripleFin_inj`,
   `tripleFin_card`)**: canonical uniqueness, order-embedding, and cardinality lemmas for
   strictly ordered pairs and triples in `Fin n`.

## Main declarations

- `Papers.arxiv_2608_24081.StrongDeterminantQuestion`,
  `Papers.arxiv_2608_24081.WeakDeterminantQuestion`
- `Papers.arxiv_2608_24081.pairFin_inj`, `Papers.arxiv_2608_24081.orderEmbOfFin_pair`,
  `Papers.arxiv_2608_24081.tripleFin_inj`, `Papers.arxiv_2608_24081.tripleFin_card`
- `Papers.arxiv_2608_24081.embedLast`, `Papers.arxiv_2608_24081.basisLast`
- `Papers.arxiv_2608_24081.insert_one_basisLast_num_den`,
  `Papers.arxiv_2608_24081.insert_two_basisLast_num_den`,
  `Papers.arxiv_2608_24081.map_embedding_num_den`

## Source correspondence

- Question C (, L253–259): `StrongDeterminantQuestion`.
- Question D (, L273–278): `WeakDeterminantQuestion`.
- Higher-dimensional lifting arguments in Section 3.1 (L1267–1271) and Section 3.3
  (L1411–1415, L1445–1449): `insert_one_basisLast_num_den`, `insert_two_basisLast_num_den`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators Matrix

namespace Papers.arxiv_2608_24081

section Questions

/-- Formal statement of Question C (`ques:p-determinant`): for a given exponent `p` and dimension
`n`, every finite sequence `U : Fin N → EuclideanSpace ℝ (Fin n)`, unit vector `v`, and split
`N' < N` satisfies
$R_{\mathcal{U},v}^{(p)}[1,N'] + R_{\mathcal{U},v}^{(p)}[N'+1,N] \le R_{\mathcal{U},v}^{(p)}[1,N]$.
-/
def StrongDeterminantQuestion (p : ℝ) (n : ℕ) : Prop :=
  ∀ ⦃N N' : ℕ⦄, N' < N → ∀ (U : Fin N → EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n)), ‖v‖ = 1 →
    determinantRatio U v p 1 N' + determinantRatio U v p (N' + 1) N ≤
      determinantRatio U v p 1 N

/-- Definitional unfolding of `StrongDeterminantQuestion`. -/
theorem strongDeterminantQuestion_def (p : ℝ) (n : ℕ) :
    StrongDeterminantQuestion p n =
      (∀ ⦃N N' : ℕ⦄, N' < N → ∀ (U : Fin N → EuclideanSpace ℝ (Fin n))
        (v : EuclideanSpace ℝ (Fin n)), ‖v‖ = 1 →
        determinantRatio U v p 1 N' + determinantRatio U v p (N' + 1) N ≤
          determinantRatio U v p 1 N) := by rfl

/-- Characterization of `StrongDeterminantQuestion`. -/
@[simp, grind =]
theorem strongDeterminantQuestion_iff {p : ℝ} {n : ℕ} :
    StrongDeterminantQuestion p n ↔
      ∀ ⦃N N' : ℕ⦄, N' < N → ∀ (U : Fin N → EuclideanSpace ℝ (Fin n))
        (v : EuclideanSpace ℝ (Fin n)), ‖v‖ = 1 →
        determinantRatio U v p 1 N' + determinantRatio U v p (N' + 1) N ≤
          determinantRatio U v p 1 N := Iff.rfl

/-- Formal statement of Question D (`ques:p-determinant-weak`): for a given exponent `p` and
dimension `n`, every finite sequence `U : Fin N → EuclideanSpace ℝ (Fin n)`, unit vector `v`, and
prefix length `N' ≤ N` satisfies
$R_{\mathcal{U},v}^{(p)}[1,N'] \le R_{\mathcal{U},v}^{(p)}[1,N]$. -/
def WeakDeterminantQuestion (p : ℝ) (n : ℕ) : Prop :=
  ∀ ⦃N N' : ℕ⦄, N' ≤ N → ∀ (U : Fin N → EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n)), ‖v‖ = 1 →
    determinantRatio U v p 1 N' ≤ determinantRatio U v p 1 N

/-- Definitional unfolding of `WeakDeterminantQuestion`. -/
theorem weakDeterminantQuestion_def (p : ℝ) (n : ℕ) :
    WeakDeterminantQuestion p n =
      (∀ ⦃N N' : ℕ⦄, N' ≤ N → ∀ (U : Fin N → EuclideanSpace ℝ (Fin n))
        (v : EuclideanSpace ℝ (Fin n)), ‖v‖ = 1 →
        determinantRatio U v p 1 N' ≤ determinantRatio U v p 1 N) := by rfl

/-- Characterization of `WeakDeterminantQuestion`. -/
@[simp, grind =]
theorem weakDeterminantQuestion_iff {p : ℝ} {n : ℕ} :
    WeakDeterminantQuestion p n ↔
      ∀ ⦃N N' : ℕ⦄, N' ≤ N → ∀ (U : Fin N → EuclideanSpace ℝ (Fin n))
        (v : EuclideanSpace ℝ (Fin n)), ‖v‖ = 1 →
        determinantRatio U v p 1 N' ≤ determinantRatio U v p 1 N := Iff.rfl

end Questions

section CombinatorialHelpers

/-- Two strictly ordered pairs in `Fin n` with equal underlying `Finset`s have equal entries. -/
theorem pairFin_inj {n : ℕ} {a₁ b₁ a₂ b₂ : Fin n} (h₁ : a₁ < b₁) (h₂ : a₂ < b₂)
    (heq : ({a₁, b₁} : Finset (Fin n)) = {a₂, b₂}) : a₁ = a₂ ∧ b₁ = b₂ := by
  have hm1 : a₁ ∈ ({a₂, b₂} : Finset (Fin n)) := heq ▸ Finset.mem_insert_self _ _
  have hm2 : b₁ ∈ ({a₂, b₂} : Finset (Fin n)) :=
    heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
  have ha : a₁.1 = a₂.1 ∨ a₁.1 = b₂.1 := by rcases hm1 with rfl | rfl <;> simp
  have hb : b₁.1 = a₂.1 ∨ b₁.1 = b₂.1 := by rcases hm2 with rfl | rfl <;> simp
  exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

/-- Order embedding of a strictly ordered pair `{a, b}` in `Fin n`. -/
theorem orderEmbOfFin_pair {n : ℕ} {a b : Fin n} (hab : a < b)
    (hcard : ({a, b} : Finset (Fin n)).card = 2) :
    ({a, b} : Finset (Fin n)).orderEmbOfFin hcard = ![a, b] :=
  (Finset.orderEmbOfFin_unique (s := ({a, b} : Finset (Fin n))) (h := hcard) (f := ![a, b])
    (fun k ↦ by fin_cases k <;> simp)
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all)).symm

/-- Two strictly ordered triples in `Fin n` with equal underlying `Finset`s have equal entries. -/
theorem tripleFin_inj {n : ℕ} {a₁ b₁ c₁ a₂ b₂ c₂ : Fin n}
    (h₁ : a₁ < b₁ ∧ b₁ < c₁) (h₂ : a₂ < b₂ ∧ b₂ < c₂)
    (heq : ({a₁, b₁, c₁} : Finset (Fin n)) = {a₂, b₂, c₂}) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  have hm1 : a₁ ∈ ({a₂, b₂, c₂} : Finset (Fin n)) := heq ▸ Finset.mem_insert_self _ _
  have hm2 : b₁ ∈ ({a₂, b₂, c₂} : Finset (Fin n)) :=
    heq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hm3 : c₁ ∈ ({a₂, b₂, c₂} : Finset (Fin n)) :=
    heq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2 hm3
  have ha : a₁.1 = a₂.1 ∨ a₁.1 = b₂.1 ∨ a₁.1 = c₂.1 := by rcases hm1 with rfl | rfl | rfl <;> simp
  have hb : b₁.1 = a₂.1 ∨ b₁.1 = b₂.1 ∨ b₁.1 = c₂.1 := by rcases hm2 with rfl | rfl | rfl <;> simp
  have hc : c₁.1 = a₂.1 ∨ c₁.1 = b₂.1 ∨ c₁.1 = c₂.1 := by rcases hm3 with rfl | rfl | rfl <;> simp
  exact ⟨Fin.ext (by omega), Fin.ext (by omega), Fin.ext (by omega)⟩

/-- Cardinality of a strictly ordered triple `{a, b, c}` in `Fin n`. -/
theorem tripleFin_card {n : ℕ} {a b c : Fin n} (h : a < b ∧ b < c) :
    ({a, b, c} : Finset (Fin n)).card = 3 := by
  rw [Finset.card_insert_of_notMem, Finset.card_pair h.2.ne]; simp [h.1.ne, (h.1.trans h.2).ne]

end CombinatorialHelpers

section DimensionLift

/-- Isometric embedding `ℝ^d → ℝ^{d+1}` appending `0` in the final coordinate. -/
def embedLast {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 (Fin.snoc (WithLp.ofLp w) 0)

/-- Final standard basis vector `e_d` in `EuclideanSpace ℝ (Fin (d + 1))`. -/
def basisLast (d : ℕ) : EuclideanSpace ℝ (Fin (d + 1)) :=
  EuclideanSpace.single (Fin.last d) 1

/-- Embedding a standard basis vector shifts its index via `Fin.castSucc`. -/
theorem embedLast_single {d : ℕ} (i : Fin d) :
    embedLast (EuclideanSpace.single i (1 : ℝ)) = EuclideanSpace.single (Fin.castSucc i) 1 := by
  ext j; refine Fin.lastCases ?_ ?_ j <;> simp [embedLast, EuclideanSpace.single, Pi.single_apply]

/-- `embedLast` preserves unit vectors. -/
theorem embedLast_norm {d : ℕ} {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) :
    ‖embedLast v‖ = 1 := by
  have hsq : ‖embedLast v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc, EuclideanSpace.norm_sq_eq]
    simp [embedLast]
  nlinarith [norm_nonneg (embedLast v), norm_nonneg v]

private lemma fullAbsDet_eq_zero_of_last_eq_zero {d : ℕ}
    (w : Fin (d + 1) → EuclideanSpace ℝ (Fin (d + 1))) (hw : ∀ k, w k (Fin.last d) = 0) :
    fullAbsDet w = 0 := by
  rw [fullAbsDet_def, Matrix.det_eq_zero_of_row_eq_zero (Fin.last d) fun j ↦ hw j, abs_zero]

private lemma fullAbsDet_eq_zero_of_col_eq {d : ℕ}
    (w : Fin d → EuclideanSpace ℝ (Fin d)) {a b : Fin d} (hab : a ≠ b) (hw : w a = w b) :
    fullAbsDet w = 0 := by
  rw [fullAbsDet_def, Matrix.det_zero_of_column_eq hab (fun i ↦ congrArg (· i) hw), abs_zero]

private lemma fullAbsDet_insertNth_basisLast {d : ℕ} (p : Fin (d + 1))
    (w : Fin d → EuclideanSpace ℝ (Fin d)) :
    fullAbsDet (Fin.insertNth (α := fun _ ↦ EuclideanSpace ℝ (Fin (d + 1))) p (basisLast d)
      (fun k ↦ embedLast (w k))) = fullAbsDet w := by
  let f : Fin (d + 1) → Fin (d + 1) := Fin.lastCases p p.succAbove
  have hinj : Function.Injective f := fun i j ↦ by
    refine Fin.lastCases ?_ ?_ i <;> refine Fin.lastCases ?_ ?_ j
    · intro _; rfl
    · intro k hij; simp only [f, Fin.lastCases_last, Fin.lastCases_castSucc] at hij
      exact absurd hij (Fin.succAbove_ne p k).symm
    · intro k hij; simp only [f, Fin.lastCases_last, Fin.lastCases_castSucc] at hij
      exact absurd hij (Fin.succAbove_ne p k)
    · intro k₁ k₂ hij; simp only [f, Fin.lastCases_castSucc] at hij
      exact congrArg Fin.castSucc (p.succAbove_right_injective hij)
  let e : Fin (d + 1) ≃ Fin (d + 1) :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩)
  have hcomp : Fin.insertNth (α := fun _ ↦ EuclideanSpace ℝ (Fin (d + 1))) p (basisLast d)
      (fun k ↦ embedLast (w k)) ∘ e =
      Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin (d + 1)))
        (fun k ↦ embedLast (w k)) (basisLast d) := by
    ext j; refine Fin.lastCases ?_ ?_ j <;> simp [e, f]
  rw [← fullAbsDet_comp_equiv _ e, hcomp, fullAbsDet_def, fullAbsDet_def]
  let idx : Fin d ⊕ Unit ≃ Fin (d + 1) :=
    { toFun := Sum.elim Fin.castSucc (fun _ ↦ Fin.last d)
      invFun := Fin.lastCases (Sum.inr ()) Sum.inl
      left_inv := fun s ↦ by rcases s with i | ⟨⟩ <;> simp
      right_inv := fun j ↦ by refine Fin.lastCases ?_ ?_ j <;> simp }
  have hsub : (Matrix.of fun i j : Fin (d + 1) ↦
      (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin (d + 1)))
        (fun k ↦ embedLast (w k)) (basisLast d) j) i).submatrix idx idx =
      Matrix.fromBlocks (Matrix.of fun i j ↦ w j i) 0 0 (Matrix.of fun _ _ : Unit ↦ (1 : ℝ)) := by
    ext (i | ⟨⟩) (j | ⟨⟩) <;> simp [idx, embedLast, basisLast, EuclideanSpace.single]
  rw [← Matrix.abs_det_submatrix_equiv_equiv idx idx, hsub, Matrix.det_fromBlocks_zero₁₂,
    show (Matrix.of fun _ _ : Unit ↦ (1 : ℝ)).det = 1 by simp [Matrix.det_unique], mul_one]

private lemma projAbsDet_insertNth_basisLast {d m : ℕ} (hm : m + 1 = d)
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) (p : Fin (m + 1))
    (w : Fin m → EuclideanSpace ℝ (Fin d)) :
    projAbsDet (embedLast v)
        (fun k : Fin (d + 1 - 1) ↦
          Fin.insertNth (α := fun _ ↦ EuclideanSpace ℝ (Fin (d + 1))) p (basisLast d)
            (fun r ↦ embedLast (w r)) (Fin.cast (by omega : d + 1 - 1 = m + 1) k)) =
      projAbsDet v (fun k : Fin (d - 1) ↦ w (Fin.cast (by omega : d - 1 = m) k)) := by
  rw [projAbsDet_eq_fullAbsDet_snoc (by omega) (embedLast_norm hv),
    projAbsDet_eq_fullAbsDet_snoc (by omega) hv]; subst hm
  let w' : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1)) :=
    Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin (m + 1))) w v
  have hsnoc : (fun j : Fin (m + 1 + 1) ↦
      Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin (m + 1 + 1)))
        (fun k : Fin (m + 1 + 1 - 1) ↦
          Fin.insertNth (α := fun _ ↦ EuclideanSpace ℝ (Fin (m + 1 + 1))) p (basisLast (m + 1))
            (fun r ↦ embedLast (w r)) (Fin.cast rfl k))
        (embedLast v) (Fin.cast rfl j)) =
      Fin.insertNth (α := fun _ ↦ EuclideanSpace ℝ (Fin (m + 1 + 1))) p.castSucc
        (basisLast (m + 1)) (fun k ↦ embedLast (w' k)) := by
    ext j; refine Fin.lastCases ?_ ?_ j
    · have hlast : p.castSucc.succAbove (Fin.last m) = Fin.last (m + 1) := by
        ext; simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_last]
        split_ifs with h
        · have : p.1 < m + 1 := p.isLt; omega
        · simp
      rw [← hlast, Fin.insertNth_apply_succAbove, hlast]; simp [w']
    · intro k; simp only [Fin.cast_refl, id_eq, Fin.snoc_castSucc]
      refine Fin.succAboveCases p (by simp) (fun r ↦ ?_) k
      have hsucc : p.castSucc.succAbove r.castSucc = (p.succAbove r).castSucc := by
        ext; simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]; split_ifs <;> rfl
      rw [← hsucc]; simp only [Fin.insertNth_apply_succAbove, w', Fin.snoc_castSucc]
  rw [hsnoc, fullAbsDet_insertNth_basisLast]; rfl

private lemma mem_range_orderEmbOfFin {α : Type*} [LinearOrder α] {s : Finset α} {k : ℕ}
    (hk : s.card = k) {a : α} (ha : a ∈ s) : a ∈ Set.range (s.orderEmbOfFin hk) := by
  let g : Fin k → s := fun j ↦ ⟨s.orderEmbOfFin hk j, s.orderEmbOfFin_mem hk j⟩
  obtain ⟨j, hj⟩ := ((Fintype.bijective_iff_injective_and_card g).mpr
    ⟨fun _ _ h ↦ (s.orderEmbOfFin hk).injective (congrArg Subtype.val h), by simp [hk]⟩).2 ⟨a, ha⟩
  exact ⟨j, congrArg Subtype.val hj⟩

private lemma orderEmbOfFin_insert_eq {α : Type*} [LinearOrder α] {s : Finset α} {a : α}
    (ha : a ∉ s) {k : ℕ} (hk : s.card = k) :
    ∃ p : Fin (k + 1),
      ⇑((insert a s).orderEmbOfFin (by rw [Finset.card_insert_of_notMem ha, hk])) =
        Fin.insertNth p a (s.orderEmbOfFin hk) := by
  let s' := insert a s; have hk' : s'.card = k + 1 := by rw [Finset.card_insert_of_notMem ha, hk]
  obtain ⟨p, hp⟩ := mem_range_orderEmbOfFin hk' (Finset.mem_insert_self a s)
  have hinj : ∀ j : Fin k, s'.orderEmbOfFin hk' (p.succAbove j) ∈ s := fun j ↦
    (Finset.mem_insert.mp (s'.orderEmbOfFin_mem hk' (p.succAbove j))).resolve_left
      fun heq ↦ Fin.succAbove_ne p j ((s'.orderEmbOfFin hk').injective (heq.trans hp.symm))
  have heq_sub := Finset.orderEmbOfFin_unique hk hinj
    ((s'.orderEmbOfFin hk').strictMono.comp (Fin.strictMono_succAbove p))
  exact ⟨p, funext fun j ↦ Fin.succAboveCases p (by rw [Fin.insertNth_apply_same]; exact hp)
    (fun r ↦ by simp only [Fin.insertNth_apply_succAbove]; exact congrFun heq_sub r) j⟩

private lemma orderEmbOfFin_image_perm {α β : Type*} [LinearOrder α] [LinearOrder β]
    (f : α ↪ β) (T : Finset α) {k : ℕ} (hT : T.card = k) :
    ∃ eσ : Fin k ≃ Fin k, ∀ j : Fin k,
      (T.map f).orderEmbOfFin (by rw [Finset.card_map, hT]) j = f (T.orderEmbOfFin hT (eσ j)) := by
  let emb₁ := (T.map f).orderEmbOfFin (by rw [Finset.card_map, hT]); let emb₂ := T.orderEmbOfFin hT
  have hmem : ∀ j : Fin k, ∃ r : Fin k, f (emb₂ r) = emb₁ j := fun j ↦ by
    obtain ⟨a, ha, hfa⟩ := Finset.mem_map.mp
      ((T.map f).orderEmbOfFin_mem (by rw [Finset.card_map, hT]) j)
    obtain ⟨r, rfl⟩ := mem_range_orderEmbOfFin hT ha; exact ⟨r, hfa⟩
  let σ : Fin k → Fin k := fun j ↦ Classical.choose (hmem j)
  have hσ : ∀ j, f (emb₂ (σ j)) = emb₁ j := fun j ↦ Classical.choose_spec (hmem j)
  exact ⟨Equiv.ofBijective σ ((Fintype.bijective_iff_injective_and_card σ).mpr
    ⟨fun j₁ j₂ heq ↦ emb₁.injective ((hσ j₁).symm.trans (by rw [heq, hσ j₂])), rfl⟩),
    fun j ↦ (hσ j).symm⟩

private lemma sum_powersetCard_map_embedding {α β : Type*} [LinearOrder α] [LinearOrder β]
    (f : α ↪ β) (T : Finset α) (k : ℕ) (φ : (Fin k → β) → ℝ)
    (hperm : ∀ (w : Fin k → β) (e : Fin k ≃ Fin k), φ (w ∘ e) = φ w) :
    (∑ S' ∈ (T.map f).powersetCard k,
      if hS' : S'.card = k then φ (S'.orderEmbOfFin hS') else 0) =
      (∑ S ∈ T.powersetCard k,
        if hS : S.card = k then φ (fun j ↦ f (S.orderEmbOfFin hS j)) else 0) := by
  classical
  refine (Finset.sum_nbij (fun S : Finset α ↦ S.map f)
    (fun S hS ↦ by
      simp only [Finset.mem_powersetCard] at hS
      exact Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr
        ⟨Finset.map_subset_map.mpr hS.1, by rw [Finset.card_map, hS.2]⟩))
    (fun _ _ _ _ h ↦ Finset.map_injective f h)
    (fun S' hS' ↦ by
      simp only [Finset.mem_coe, Finset.mem_powersetCard] at hS'
      let S := T.filter (fun j ↦ f j ∈ S')
      have hmap : S.map f = S' := by
        ext x; simp only [S, Finset.mem_map, Finset.mem_filter]
        exact ⟨fun ⟨j, ⟨_, hj⟩, hjeq⟩ ↦ hjeq ▸ hj, fun hx ↦ by
          rcases Finset.mem_map.mp (hS'.1 hx) with ⟨j, hjT, rfl⟩; exact ⟨j, ⟨hjT, hx⟩, rfl⟩⟩
      exact ⟨S, Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr
        ⟨Finset.filter_subset _ _, by rw [← Finset.card_map f, hmap, hS'.2]⟩), hmap⟩)
    (fun S hS ↦ by
      simp only [Finset.mem_powersetCard] at hS
      have hcard_map : (S.map f).card = k := by rw [Finset.card_map]; exact hS.2
      rw [dite_eq_left_of_eq_true (eq_true hcard_map), dite_eq_left_of_eq_true (eq_true hS.2)]
      obtain ⟨eσ, heσ⟩ := orderEmbOfFin_image_perm f S hS.2
      rw [show ⇑((S.map f).orderEmbOfFin hcard_map) =
        (fun j ↦ f (S.orderEmbOfFin hS.2 j)) ∘ eσ from funext heσ, hperm])).symm

private lemma sum_powersetCard_insert_mem {N M k : ℕ} (embI : Fin N ↪ Fin M)
    {i₀ : Fin M} (hi₀ : i₀ ∉ (Finset.univ : Finset (Fin N)).map embI)
    (φ : Finset (Fin M) → ℝ) (ψ : Finset (Fin N) → ℝ)
    (hφψ : ∀ T : Finset (Fin N), T.card = k → φ (insert i₀ (T.map embI)) = ψ T) :
    (∑ S ∈ ((insert i₀ (Finset.univ.map embI)).powersetCard (k + 1)).filter (fun S ↦ i₀ ∈ S), φ S) =
      ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard k, ψ T := by
  have hnot : ∀ T : Finset (Fin N), i₀ ∉ T.map embI := fun T h ↦
    hi₀ (Finset.map_subset_map.mpr (Finset.subset_univ T) h)
  refine (Finset.sum_nbij (fun T : Finset (Fin N) ↦ insert i₀ (T.map embI))
    (fun T hT ↦ Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.insert_subset_insert i₀ (Finset.map_subset_map.mpr (Finset.subset_univ T)),
        by rw [Finset.card_insert_of_notMem (hnot T), Finset.card_map,
          (Finset.mem_powersetCard.mp (Finset.mem_coe.mp hT)).2]⟩,
      Finset.mem_insert_self _ _⟩))
    (fun T₁ _ T₂ _ heq ↦ by
      have herase := congrArg (fun S ↦ S.erase i₀) heq; dsimp only at herase
      rw [Finset.erase_insert (hnot T₁), Finset.erase_insert (hnot T₂)] at herase
      exact Finset.map_injective embI herase)
    (fun S hS ↦ by
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hS
      let T : Finset (Fin N) := Finset.univ.filter (fun j ↦ embI j ∈ S.erase i₀)
      have hT_map : T.map embI = S.erase i₀ := by
        ext x; simp only [T, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun ⟨j, hj, hjeq⟩ ↦ hjeq ▸ hj, fun hx ↦ ?_⟩
        obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp
          ((Finset.mem_insert.mp (hS.1.1 (Finset.mem_erase.mp hx).2)).resolve_left
            (Finset.mem_erase.mp hx).1)
        exact ⟨j, hx, rfl⟩
      refine ⟨T, Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩), ?_⟩
      · rw [← Finset.card_map embI, hT_map, Finset.card_erase_of_mem hS.2, hS.1.2]; omega
      · dsimp only; rw [hT_map, Finset.insert_erase hS.2])
    (fun T hT ↦ (hφψ T (Finset.mem_powersetCard.mp (Finset.mem_coe.mp hT)).2).symm)).symm

private lemma sum_powersetCard_insert_two {M m : ℕ} (I : Finset (Fin M))
    {i₁ i₂ : Fin M} (hne : i₁ ≠ i₂) (hi₁ : i₁ ∉ I) (hi₂ : i₂ ∉ I) (φ : Finset (Fin M) → ℝ)
    (hnone : ∀ S ∈ I.powersetCard m, φ S = 0)
    (hboth : ∀ S ∈ (insert i₁ (insert i₂ I)).powersetCard m, i₁ ∈ S → i₂ ∈ S → φ S = 0) {val : ℝ}
    (hsingle₁ : (∑ S ∈ ((insert i₁ I).powersetCard m).filter (fun S ↦ i₁ ∈ S), φ S) = val)
    (hsingle₂ : (∑ S ∈ ((insert i₂ I).powersetCard m).filter (fun S ↦ i₂ ∈ S), φ S) = val) :
    (∑ S ∈ (insert i₁ (insert i₂ I)).powersetCard m, φ S) = 2 * val := by
  let J := insert i₁ (insert i₂ I)
  have hno_i₁ : ((J.powersetCard m).filter (fun S ↦ i₁ ∉ S)) = (insert i₂ I).powersetCard m := by
    ext S; simp only [J, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_iff,
      Finset.mem_insert]
    exact ⟨fun ⟨⟨hsub, hc⟩, hn⟩ ↦ ⟨fun x hx ↦ (hsub hx).resolve_left (fun h ↦ hn (h ▸ hx)), hc⟩,
      fun ⟨hsub, hc⟩ ↦ ⟨⟨fun x hx ↦ Or.inr (hsub hx), hc⟩, fun hi ↦ (hsub hi).elim hne hi₁⟩⟩
  have honly_i₁ : (((J.powersetCard m).filter (fun S ↦ i₁ ∈ S)).filter (fun S ↦ i₂ ∉ S)) =
      ((insert i₁ I).powersetCard m).filter (fun S ↦ i₁ ∈ S) := by
    ext S; simp only [J, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_iff,
      Finset.mem_insert]
    exact ⟨fun ⟨⟨⟨hsub, hc⟩, hi1⟩, hi2⟩ ↦
        ⟨⟨fun x hx ↦ (hsub hx).imp_right (fun h ↦ h.resolve_left (fun e ↦ hi2 (e ▸ hx))), hc⟩, hi1⟩,
      fun ⟨⟨hsub, hc⟩, hi1⟩ ↦
        ⟨⟨⟨fun x hx ↦ (hsub hx).imp_right Or.inr, hc⟩, hi1⟩,
          fun hi2 ↦ (hsub hi2).elim hne.symm hi₂⟩⟩
  have hno_i₂ : (∑ S ∈ ((insert i₂ I).powersetCard m).filter (fun S ↦ i₂ ∉ S), φ S) = 0 :=
    Finset.sum_eq_zero fun S hS ↦ by
      simp only [Finset.mem_filter, Finset.mem_powersetCard] at hS
      exact hnone S (Finset.mem_powersetCard.mpr ⟨fun x hx ↦
        (Finset.mem_insert.mp (hS.1.1 hx)).resolve_left (fun h ↦ hS.2 (h ▸ hx)), hS.1.2⟩)
  rw [← Finset.sum_filter_add_sum_filter_not (J.powersetCard m) (fun S ↦ i₁ ∈ S), hno_i₁,
    ← Finset.sum_filter_add_sum_filter_not ((insert i₂ I).powersetCard m) (fun S ↦ i₂ ∈ S),
    hsingle₂, hno_i₂, add_zero,
    ← Finset.sum_filter_add_sum_filter_not ((J.powersetCard m).filter (fun S ↦ i₁ ∈ S))
      (fun S ↦ i₂ ∈ S),
    Finset.sum_eq_zero (fun S hS ↦ by
      simp only [Finset.mem_filter] at hS; exact hboth S hS.1.1 hS.1.2 hS.2),
    zero_add, honly_i₁, hsingle₁, two_mul]

private structure BasisLastDetRules (d k : ℕ) where
  detHi : (Fin (k + 1) → EuclideanSpace ℝ (Fin (d + 1))) → ℝ
  detLo : (Fin k → EuclideanSpace ℝ (Fin d)) → ℝ
  hperm : ∀ (w : Fin k → EuclideanSpace ℝ (Fin d)) (e : Fin k ≃ Fin k), detLo (w ∘ e) = detLo w
  hins : ∀ (pos : Fin (k + 1)) (w : Fin k → EuclideanSpace ℝ (Fin d)),
    detHi (Fin.insertNth (α := fun _ ↦ EuclideanSpace ℝ (Fin (d + 1))) pos (basisLast d)
      (fun r ↦ embedLast (w r))) = detLo w
  hzero : ∀ w : Fin (k + 1) → EuclideanSpace ℝ (Fin (d + 1)),
    (∀ r, w r (Fin.last d) = 0) → detHi w = 0
  hcol : ∀ (w : Fin (k + 1) → EuclideanSpace ℝ (Fin (d + 1))) {a b : Fin (k + 1)},
    a ≠ b → w a = w b → detHi w = 0

private lemma sum_powersetCard_insert_basisLast_single {d k N M : ℕ}
    (R : BasisLastDetRules d k) (W : Fin N → EuclideanSpace ℝ (Fin d)) {p : ℝ}
    (U : Fin M → EuclideanSpace ℝ (Fin (d + 1))) (embI : Fin N ↪ Fin M)
    (hI : ∀ j : Fin N, U (embI j) = embedLast (W j)) {i₀ : Fin M}
    (hi₀ : i₀ ∉ (Finset.univ : Finset (Fin N)).map embI) (hu₀ : U i₀ = basisLast d) :
    (∑ S ∈ ((insert i₀ (Finset.univ.map embI)).powersetCard (k + 1)).filter (fun S ↦ i₀ ∈ S),
      if hS : S.card = k + 1 then (R.detHi (fun r ↦ U (S.orderEmbOfFin hS r))) ^ p else 0) =
      (∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
        if hT : T.card = k then (R.detLo (fun r ↦ W (T.orderEmbOfFin hT r))) ^ p else 0) := by
  refine sum_powersetCard_insert_mem embI hi₀ _ _ fun T hT ↦ ?_
  have hnot : i₀ ∉ T.map embI := fun h ↦
    hi₀ (Finset.map_subset_map.mpr (Finset.subset_univ T) h)
  have hcard : (insert i₀ (T.map embI)).card = k + 1 := by
    rw [Finset.card_insert_of_notMem hnot, Finset.card_map, hT]
  rw [dite_eq_left_of_eq_true (eq_true hcard), dite_eq_left_of_eq_true (eq_true hT)]
  obtain ⟨pos, hpos⟩ := orderEmbOfFin_insert_eq hnot (by rw [Finset.card_map, hT])
  obtain ⟨eσ, heσ⟩ := orderEmbOfFin_image_perm embI T hT
  have hw : (fun r : Fin (k + 1) ↦ U ((insert i₀ (T.map embI)).orderEmbOfFin hcard r)) =
      Fin.insertNth (α := fun _ ↦ EuclideanSpace ℝ (Fin (d + 1))) pos (basisLast d)
        (fun r ↦ embedLast (W (T.orderEmbOfFin hT (eσ r)))) := by
    ext r; rw [hpos]; refine Fin.succAboveCases pos (by simp [hu₀]) (fun q ↦ ?_) r
    simp only [Fin.insertNth_apply_succAbove, heσ q]
    exact congrArg (fun v : EuclideanSpace ℝ (Fin (d + 1)) ↦ v _) (hI _)
  rw [hw, R.hins, show (fun r : Fin k ↦ W (T.orderEmbOfFin hT (eσ r))) =
    (fun r : Fin k ↦ W (T.orderEmbOfFin hT r)) ∘ eσ from rfl, R.hperm]

private lemma sum_powersetCard_subset_basisLast_zero {d k N M : ℕ}
    (R : BasisLastDetRules d k) (W : Fin N → EuclideanSpace ℝ (Fin d)) {p : ℝ} (hp₀ : 0 < p)
    (U : Fin M → EuclideanSpace ℝ (Fin (d + 1))) (embI : Fin N ↪ Fin M)
    (hI : ∀ j : Fin N, U (embI j) = embedLast (W j)) {S : Finset (Fin M)}
    (hsub : S ⊆ (Finset.univ : Finset (Fin N)).map embI) (hcard : S.card = k + 1) :
    (if hS : S.card = k + 1 then (R.detHi (fun r ↦ U (S.orderEmbOfFin hS r))) ^ p else 0) = 0 := by
  rw [dite_eq_left_of_eq_true (eq_true hcard)]
  have hlast : ∀ r : Fin (k + 1), U (S.orderEmbOfFin hcard r) (Fin.last d) = 0 := fun r ↦ by
    obtain ⟨j, _, hj⟩ := Finset.mem_map.mp (hsub (S.orderEmbOfFin_mem hcard r))
    rw [← hj, hI j]; simp [embedLast]
  rw [R.hzero _ hlast, Real.zero_rpow hp₀.ne']

private lemma sum_powersetCard_insert_basisLast {d k N M : ℕ}
    (R : BasisLastDetRules d k) (W : Fin N → EuclideanSpace ℝ (Fin d)) {p : ℝ} (hp₀ : 0 < p)
    (U : Fin M → EuclideanSpace ℝ (Fin (d + 1))) (embI : Fin N ↪ Fin M)
    (hI : ∀ j : Fin N, U (embI j) = embedLast (W j)) {i₀ : Fin M}
    (hi₀ : i₀ ∉ (Finset.univ : Finset (Fin N)).map embI) (hu₀ : U i₀ = basisLast d) :
    (∑ S ∈ (insert i₀ (Finset.univ.map embI)).powersetCard (k + 1),
      if hS : S.card = k + 1 then (R.detHi (fun r ↦ U (S.orderEmbOfFin hS r))) ^ p else 0) =
      (∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
        if hT : T.card = k then (R.detLo (fun r ↦ W (T.orderEmbOfFin hT r))) ^ p else 0) := by
  rw [← Finset.sum_filter_add_sum_filter_not ((insert i₀ (Finset.univ.map embI)).powersetCard _)
      (fun S ↦ i₀ ∈ S), sum_powersetCard_insert_basisLast_single R W U embI hI hi₀ hu₀, add_comm,
    Finset.sum_eq_zero (fun S hS ↦ by
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
      exact sum_powersetCard_subset_basisLast_zero R W hp₀ U embI hI
        (fun x hx ↦ (Finset.mem_insert.mp (hS.1.1 hx)).resolve_left (fun h ↦ hS.2 (h ▸ hx)))
        hS.1.2), zero_add]

private lemma sum_powersetCard_insert_two_basisLast {d k N M : ℕ}
    (R : BasisLastDetRules d k) (W : Fin N → EuclideanSpace ℝ (Fin d)) {p : ℝ} (hp₀ : 0 < p)
    (U : Fin M → EuclideanSpace ℝ (Fin (d + 1))) (embI : Fin N ↪ Fin M)
    (hI : ∀ j : Fin N, U (embI j) = embedLast (W j)) {i₁ i₂ : Fin M} (hne : i₁ ≠ i₂)
    (hi₁ : i₁ ∉ (Finset.univ : Finset (Fin N)).map embI)
    (hi₂ : i₂ ∉ (Finset.univ : Finset (Fin N)).map embI)
    (hu₁ : U i₁ = basisLast d) (hu₂ : U i₂ = basisLast d) :
    (∑ S ∈ (insert i₁ (insert i₂ (Finset.univ.map embI))).powersetCard (k + 1),
      if hS : S.card = k + 1 then (R.detHi (fun r ↦ U (S.orderEmbOfFin hS r))) ^ p else 0) =
      2 * (∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
        if hT : T.card = k then (R.detLo (fun r ↦ W (T.orderEmbOfFin hT r))) ^ p else 0) :=
  sum_powersetCard_insert_two (Finset.univ.map embI) hne hi₁ hi₂ _
    (fun S hS ↦ by
      rw [Finset.mem_powersetCard] at hS
      exact sum_powersetCard_subset_basisLast_zero R W hp₀ U embI hI hS.1 hS.2)
    (fun S hS hi1 hi2 ↦ by
      rw [Finset.mem_powersetCard] at hS; rw [dite_eq_left_of_eq_true (eq_true hS.2)]
      obtain ⟨a, ha⟩ := mem_range_orderEmbOfFin hS.2 hi1
      obtain ⟨b, hb⟩ := mem_range_orderEmbOfFin hS.2 hi2
      rw [R.hcol (a := a) (b := b) (fun r : Fin (k + 1) ↦ U (S.orderEmbOfFin hS.2 r))
        (fun h ↦ hne (ha.symm.trans (by rw [h, hb]))) (by rw [ha, hb, hu₁, hu₂]),
        Real.zero_rpow hp₀.ne'])
    (sum_powersetCard_insert_basisLast_single R W U embI hI hi₁ hu₁)
    (sum_powersetCard_insert_basisLast_single R W U embI hI hi₂ hu₂)

private def fullAbsDetRules (d : ℕ) : BasisLastDetRules d d where
  detHi := fullAbsDet; detLo := fullAbsDet
  hperm := fullAbsDet_comp_equiv; hins := fullAbsDet_insertNth_basisLast
  hzero := fullAbsDet_eq_zero_of_last_eq_zero
  hcol w {_ _} hab hw := fullAbsDet_eq_zero_of_col_eq w hab hw

private def projAbsDetRules {d m : ℕ} (hm : m + 1 = d) (hm1 : d - 1 = m)
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) : BasisLastDetRules d m where
  detHi w := projAbsDet (embedLast v) (fun k ↦ w (Fin.cast (by omega) k))
  detLo w := projAbsDet v (fun k ↦ w (Fin.cast (by omega) k))
  hperm w eσ := by subst hm1; exact projAbsDet_comp_equiv v w eσ
  hins pos w := projAbsDet_insertNth_basisLast hm hv pos w
  hzero w hw := by
    rw [projAbsDet_eq_fullAbsDet_snoc (by omega) (embedLast_norm hv)]
    refine fullAbsDet_eq_zero_of_last_eq_zero _ fun j ↦ Fin.lastCases (by simp [embedLast]) ?_ j
    intro k; simp only [Fin.cast_refl, id_eq, Fin.snoc_castSucc]; exact hw _
  hcol w {a b} hab hw := by
    rw [projAbsDet_eq_fullAbsDet_snoc (by omega) (embedLast_norm hv)]
    exact fullAbsDet_eq_zero_of_col_eq _
      (a := (Fin.cast (by omega : m + 1 = d + 1 - 1) a).castSucc)
      (b := (Fin.cast (by omega : m + 1 = d + 1 - 1) b).castSucc)
      (fun h ↦ hab (by have h1 := Fin.castSucc_injective _ h; ext; simpa using congrArg Fin.val h1))
      (by simp [Fin.snoc_castSucc, hw])

/-- Appending one copy of `basisLast d` to a family of embedded vectors preserves both
`determinantNum` and `determinantDen`. -/
theorem insert_one_basisLast_num_den {d N M : ℕ} (hd : 1 ≤ d)
    (W : Fin N → EuclideanSpace ℝ (Fin d)) {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1)
    {p : ℝ} (hp₀ : 0 < p) (U : Fin M → EuclideanSpace ℝ (Fin (d + 1))) (embI : Fin N ↪ Fin M)
    (hI : ∀ j : Fin N, U (embI j) = embedLast (W j)) {i₀ : Fin M}
    (hi₀ : i₀ ∉ (Finset.univ : Finset (Fin N)).map embI) (hu₀ : U i₀ = basisLast d) :
    determinantNum U p (insert i₀ (Finset.univ.map embI)) = determinantNum W p Finset.univ ∧
    determinantDen U (embedLast v) p (insert i₀ (Finset.univ.map embI)) =
      determinantDen W v p Finset.univ := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, (Nat.sub_add_cancel hd).symm⟩
  rw [determinantNum_def, determinantNum_def, determinantDen_def, determinantDen_def]
  exact ⟨sum_powersetCard_insert_basisLast (fullAbsDetRules (d' + 1)) W hp₀ U embI hI hi₀ hu₀,
    sum_powersetCard_insert_basisLast (projAbsDetRules rfl rfl hv) W hp₀ U embI hI hi₀ hu₀⟩

/-- Appending two distinct copies of `basisLast d` to a family of embedded vectors multiplies both
`determinantNum` and `determinantDen` by `2`. -/
theorem insert_two_basisLast_num_den {d N M : ℕ} (hd : 1 ≤ d)
    (W : Fin N → EuclideanSpace ℝ (Fin d)) {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1)
    {p : ℝ} (hp₀ : 0 < p) (U : Fin M → EuclideanSpace ℝ (Fin (d + 1))) (embI : Fin N ↪ Fin M)
    (hI : ∀ j : Fin N, U (embI j) = embedLast (W j)) {i₁ i₂ : Fin M} (hne : i₁ ≠ i₂)
    (hi₁ : i₁ ∉ (Finset.univ : Finset (Fin N)).map embI)
    (hi₂ : i₂ ∉ (Finset.univ : Finset (Fin N)).map embI)
    (hu₁ : U i₁ = basisLast d) (hu₂ : U i₂ = basisLast d) :
    determinantNum U p (insert i₁ (insert i₂ (Finset.univ.map embI))) =
      2 * determinantNum W p Finset.univ ∧
    determinantDen U (embedLast v) p (insert i₁ (insert i₂ (Finset.univ.map embI))) =
      2 * determinantDen W v p Finset.univ := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, (Nat.sub_add_cancel hd).symm⟩
  rw [determinantNum_def, determinantNum_def, determinantDen_def, determinantDen_def]
  exact ⟨sum_powersetCard_insert_two_basisLast (fullAbsDetRules (d' + 1))
      W hp₀ U embI hI hne hi₁ hi₂ hu₁ hu₂,
    sum_powersetCard_insert_two_basisLast (projAbsDetRules rfl rfl hv)
      W hp₀ U embI hI hne hi₁ hi₂ hu₁ hu₂⟩

/-- Reindexing an index subset via an injective map `f : Fin N ↪ Fin M` preserves `determinantNum`
and `determinantDen`. -/
theorem map_embedding_num_den {d N M : ℕ} (f : Fin N ↪ Fin M)
    (U : Fin M → EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin d)) (p : ℝ)
    (T : Finset (Fin N)) :
    determinantNum U p (T.map f) = determinantNum (fun j ↦ U (f j)) p T ∧
    determinantDen U v p (T.map f) = determinantDen (fun j ↦ U (f j)) v p T := by
  rw [determinantNum_def, determinantNum_def, determinantDen_def, determinantDen_def]
  exact ⟨sum_powersetCard_map_embedding f T d
      (fun w : Fin d → Fin M ↦ (fullAbsDet (fun r ↦ U (w r))) ^ p)
      (fun w e ↦ congrArg (· ^ p) (fullAbsDet_comp_equiv (fun r ↦ U (w r)) e)),
    sum_powersetCard_map_embedding f T (d - 1)
      (fun w : Fin (d - 1) → Fin M ↦ (projAbsDet v (fun r ↦ U (w r))) ^ p)
      (fun w e ↦ congrArg (· ^ p) (projAbsDet_comp_equiv v (fun r ↦ U (w r)) e))⟩

end DimensionLift

end Papers.arxiv_2608_24081
