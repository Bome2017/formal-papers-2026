module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haocong Chen, Jiacheng An, Fengling Li,
   "Coloring-allowed Invariants and the 4-phases Functions of Knotoids", arXiv:2606.10362 (v1),
   https://arxiv.org/abs/2606.10362. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_10362.ChengColoring

/-!
# Reidemeister Move Laws for Degrees, Sides, and Coloring Numbers (Lemma 3.1)

This module proves **Lemma 3.1 (1)–(3)** and the underlying chord-side, degree, lead-side, and
intersection-index transformation laws for Polyak's generating set of oriented Reidemeister moves
`Ω₁a`, `Ω₁b`, `Ω₂a`, and `Ω₃a`:

* `Ω₁a` / `Ω₁b` (`insertKink`): `u(c₀) = 0` for the new kink crossing and preservation of
  `isLeadLeft`, `pointsRight`, `pointsLeft`, `d(c)`, `i(c)`, and `u(c)` on all other crossings.
* `Ω₂a` (`Omega2aWitness`): `u(c₁) + u(c₂) = 0`, `d(c₁) = d(c₂)`, `i(c₁) = i(c₂)`,
  `isLeadLeft c₁ = isLeadLeft c₂`, and preservation on all untouched crossings.
* `Ω₃a` (`Omega3aWitness`): the exact even/odd cyclic strand-order dichotomy for local interlacing
  among `{c₁, c₂, c₃}`, preservation of `isLeadLeft`, `d(c)`, `i(c)`, and `u(c)` on all crossings,
  and the degree-sum identity `d(c₂) = d(c₁) + d(c₃)`.
-/

public section

namespace Papers.arxiv_2606_10362

open scoped BigOperators
open TauCeti TauCeti.BasedOrientedGaussCode KnotTheory.GaussCode

variable {n : ℕ}

/-! ### `Ω₁a` and `Ω₁b` Move Laws (Lemma 3.1(1)) -/

section Omega1

private theorem kinkVisitEquiv_inl_strictMono (k : Fin (2 * n + 1)) :
    StrictMono (fun j : Fin (2 * n) => kinkVisitEquiv n k (.inl j)) := by
  intro i j hij
  simp only [Fin.lt_def, kinkVisitEquiv_apply_inl_val] at hij ⊢
  split_ifs <;> omega

private theorem overVisit_insertKink_castSucc (D : BasedOrientedGaussCode n)
    (k : Fin (2 * n + 1)) (o : Bool) (ε : ℤˣ) (c : Fin n) :
    (D.insertKink k o ε).overVisit c.castSucc = kinkVisitEquiv n k (.inl (D.overVisit c)) :=
  overVisit_eq_of_visit_of_over
    (by simp [visit_insertKink_inl]) (by simp [over_insertKink_inl])

private theorem underVisit_insertKink_castSucc (D : BasedOrientedGaussCode n)
    (k : Fin (2 * n + 1)) (o : Bool) (ε : ℤˣ) (c : Fin n) :
    (D.insertKink k o ε).underVisit c.castSucc = kinkVisitEquiv n k (.inl (D.underVisit c)) :=
  underVisit_eq_of_visit_of_not_over
    (by simp [visit_insertKink_inl]) (by simp [over_insertKink_inl])

private theorem overVisit_insertKink_last (D : BasedOrientedGaussCode n)
    (k : Fin (2 * n + 1)) (o : Bool) (ε : ℤˣ) :
    (D.insertKink k o ε).overVisit (Fin.last n) =
      if o then kinkVisitEquiv n k (.inr 0) else kinkVisitEquiv n k (.inr 1) := by
  cases o
  · exact overVisit_eq_of_visit_of_over
      (visit_insertKink_inr D k false ε 1) (by simp [over_insertKink_inr_one])
  · exact overVisit_eq_of_visit_of_over
      (visit_insertKink_inr D k true ε 0) (by simp [over_insertKink_inr_zero])

private theorem underVisit_insertKink_last (D : BasedOrientedGaussCode n)
    (k : Fin (2 * n + 1)) (o : Bool) (ε : ℤˣ) :
    (D.insertKink k o ε).underVisit (Fin.last n) =
      if o then kinkVisitEquiv n k (.inr 1) else kinkVisitEquiv n k (.inr 0) := by
  cases o
  · exact underVisit_eq_of_visit_of_not_over
      (visit_insertKink_inr D k false ε 0) (by simp [over_insertKink_inr_zero])
  · exact underVisit_eq_of_visit_of_not_over
      (visit_insertKink_inr D k true ε 1) (by simp [over_insertKink_inr_one])

theorem isLeadLeft_insertKink_castSucc (D : BasedOrientedGaussCode n)
    (k : Fin (2 * n + 1)) (o : Bool) (ε : ℤˣ) (c : Fin n) :
    (D.insertKink k o ε).isLeadLeft c.castSucc = D.isLeadLeft c := by
  simp only [isLeadLeft_def, overVisit_insertKink_castSucc, underVisit_insertKink_castSucc,
    (kinkVisitEquiv_inl_strictMono k).lt_iff_lt]

private theorem not_inInterior_insertKink_last (D : BasedOrientedGaussCode n)
    (k : Fin (2 * n + 1)) (o : Bool) (ε : ℤˣ) (x : Fin (2 * (n + 1))) :
    ¬ (D.insertKink k o ε).inInterior (Fin.last n) x := by
  rw [inInterior_def, (D.insertKink k o ε).firstVisit_def, (D.insertKink k o ε).secondVisit_def,
    overVisit_insertKink_last, underVisit_insertKink_last]
  have hlt : kinkVisitEquiv n k (.inr 0) < kinkVisitEquiv n k (.inr 1) := by
    simp [Fin.lt_def, kinkVisitEquiv_apply_inr_val]
  rintro ⟨h1, h2⟩
  cases o <;> simp only [Bool.false_eq_true, ↓reduceIte,
    min_eq_right hlt.le, max_eq_left hlt.le,
    min_eq_left hlt.le, max_eq_right hlt.le] at h1 h2 <;>
  · simp only [Fin.lt_def, kinkVisitEquiv_apply_inr_val] at h1 h2
    omega

theorem not_pointsIntoLead_insertKink_last (D : BasedOrientedGaussCode n)
    (k : Fin (2 * n + 1)) (o : Bool) (ε : ℤˣ) (e : Fin (n + 1)) :
    ¬ (D.insertKink k o ε).pointsIntoLead (Fin.last n) e :=
  fun h => not_inInterior_insertKink_last D k o ε _ ((pointsIntoLead_def ..).mp h).1

theorem not_pointsOutOfLead_insertKink_last (D : BasedOrientedGaussCode n)
    (k : Fin (2 * n + 1)) (o : Bool) (ε : ℤˣ) (e : Fin (n + 1)) :
    ¬ (D.insertKink k o ε).pointsOutOfLead (Fin.last n) e :=
  fun h => not_inInterior_insertKink_last D k o ε _ ((pointsOutOfLead_def ..).mp h).2

theorem not_pointsIntoLead_insertKink_castSucc_last (D : BasedOrientedGaussCode n)
    (k : Fin (2 * n + 1)) (o : Bool) (ε : ℤˣ) (c : Fin n) :
    ¬ (D.insertKink k o ε).pointsIntoLead c.castSucc (Fin.last n) := by
  intro h
  have hinter : (D.insertKink k o ε).Interlaces (Fin.last n) c.castSucc :=
    (((D.insertKink k o ε).interlaces_iff_pointsIntoLead_or_pointsOutOfLead _ _).mpr
      (Or.inl h)).symm
  rcases ((D.insertKink k o ε).interlaces_iff_pointsIntoLead_or_pointsOutOfLead _ _).mp hinter with
    h' | h'
  · exact not_pointsIntoLead_insertKink_last D k o ε _ h'
  · exact not_pointsOutOfLead_insertKink_last D k o ε _ h'

theorem not_pointsOutOfLead_insertKink_castSucc_last (D : BasedOrientedGaussCode n)
    (k : Fin (2 * n + 1)) (o : Bool) (ε : ℤˣ) (c : Fin n) :
    ¬ (D.insertKink k o ε).pointsOutOfLead c.castSucc (Fin.last n) := by
  intro h
  have hinter : (D.insertKink k o ε).Interlaces (Fin.last n) c.castSucc :=
    (((D.insertKink k o ε).interlaces_iff_pointsIntoLead_or_pointsOutOfLead _ _).mpr
      (Or.inr h)).symm
  rcases ((D.insertKink k o ε).interlaces_iff_pointsIntoLead_or_pointsOutOfLead _ _).mp hinter with
    h' | h'
  · exact not_pointsIntoLead_insertKink_last D k o ε _ h'
  · exact not_pointsOutOfLead_insertKink_last D k o ε _ h'

theorem pointsIntoLead_insertKink_castSucc (D : BasedOrientedGaussCode n)
    (k : Fin (2 * n + 1)) (o : Bool) (ε : ℤˣ) (c e : Fin n) :
    (D.insertKink k o ε).pointsIntoLead c.castSucc e.castSucc ↔ D.pointsIntoLead c e := by
  have hm := kinkVisitEquiv_inl_strictMono k
  have hf : (D.insertKink k o ε).firstVisit c.castSucc =
      kinkVisitEquiv n k (.inl (D.firstVisit c)) := by
    rw [firstVisit_def, firstVisit_def, overVisit_insertKink_castSucc,
      underVisit_insertKink_castSucc, hm.monotone.map_min]
  have hs : (D.insertKink k o ε).secondVisit c.castSucc =
      kinkVisitEquiv n k (.inl (D.secondVisit c)) := by
    rw [secondVisit_def, secondVisit_def, overVisit_insertKink_castSucc,
      underVisit_insertKink_castSucc, hm.monotone.map_max]
  simp only [pointsIntoLead_def, inInterior_def, inExterior_def, hf, hs,
    overVisit_insertKink_castSucc, underVisit_insertKink_castSucc, hm.lt_iff_lt]

theorem pointsOutOfLead_insertKink_castSucc (D : BasedOrientedGaussCode n)
    (k : Fin (2 * n + 1)) (o : Bool) (ε : ℤˣ) (c e : Fin n) :
    (D.insertKink k o ε).pointsOutOfLead c.castSucc e.castSucc ↔ D.pointsOutOfLead c e := by
  have hm := kinkVisitEquiv_inl_strictMono k
  have hf : (D.insertKink k o ε).firstVisit c.castSucc =
      kinkVisitEquiv n k (.inl (D.firstVisit c)) := by
    rw [firstVisit_def, firstVisit_def, overVisit_insertKink_castSucc,
      underVisit_insertKink_castSucc, hm.monotone.map_min]
  have hs : (D.insertKink k o ε).secondVisit c.castSucc =
      kinkVisitEquiv n k (.inl (D.secondVisit c)) := by
    rw [secondVisit_def, secondVisit_def, overVisit_insertKink_castSucc,
      underVisit_insertKink_castSucc, hm.monotone.map_max]
  simp only [pointsOutOfLead_def, inInterior_def, inExterior_def, hf, hs,
    overVisit_insertKink_castSucc, underVisit_insertKink_castSucc, hm.lt_iff_lt]

theorem pointsRight_insertKink_castSucc (D : BasedOrientedGaussCode n)
    (k : Fin (2 * n + 1)) (o : Bool) (ε : ℤˣ) (c e : Fin n) :
    (D.insertKink k o ε).pointsRight c.castSucc e.castSucc ↔ D.pointsRight c e := by
  simp only [pointsRight_def, isLeadLeft_insertKink_castSucc,
    pointsOutOfLead_insertKink_castSucc, pointsIntoLead_insertKink_castSucc]

theorem pointsLeft_insertKink_castSucc (D : BasedOrientedGaussCode n)
    (k : Fin (2 * n + 1)) (o : Bool) (ε : ℤˣ) (c e : Fin n) :
    (D.insertKink k o ε).pointsLeft c.castSucc e.castSucc ↔ D.pointsLeft c e := by
  simp only [pointsLeft_def, isLeadLeft_insertKink_castSucc,
    pointsOutOfLead_insertKink_castSucc, pointsIntoLead_insertKink_castSucc]

theorem not_pointsRight_insertKink_castSucc_last (D : BasedOrientedGaussCode n)
    (k : Fin (2 * n + 1)) (o : Bool) (ε : ℤˣ) (c : Fin n) :
    ¬ (D.insertKink k o ε).pointsRight c.castSucc (Fin.last n) := by
  rw [pointsRight_def]
  split_ifs
  · exact not_pointsOutOfLead_insertKink_castSucc_last D k o ε c
  · exact not_pointsIntoLead_insertKink_castSucc_last D k o ε c

theorem not_pointsLeft_insertKink_castSucc_last (D : BasedOrientedGaussCode n)
    (k : Fin (2 * n + 1)) (o : Bool) (ε : ℤˣ) (c : Fin n) :
    ¬ (D.insertKink k o ε).pointsLeft c.castSucc (Fin.last n) := by
  rw [pointsLeft_def]
  split_ifs
  · exact not_pointsIntoLead_insertKink_castSucc_last D k o ε c
  · exact not_pointsOutOfLead_insertKink_castSucc_last D k o ε c

theorem intersectionIndex_insertKink_last (D : BasedOrientedGaussCode n)
    (k : Fin (2 * n + 1)) (o : Bool) (ε : ℤˣ) :
    (D.insertKink k o ε).intersectionIndex (Fin.last n) = 0 := by
  rw [intersectionIndex_def, leadOutFinset_def, leadInFinset_def]
  have h1 : (Finset.univ.filter fun e => (D.insertKink k o ε).pointsOutOfLead (Fin.last n) e) =
      ∅ := Finset.filter_eq_empty_iff.mpr fun e _ => not_pointsOutOfLead_insertKink_last D k o ε e
  have h2 : (Finset.univ.filter fun e => (D.insertKink k o ε).pointsIntoLead (Fin.last n) e) =
      ∅ := Finset.filter_eq_empty_iff.mpr fun e _ => not_pointsIntoLead_insertKink_last D k o ε e
  simp [h1, h2]

theorem degree_insertKink_last (D : BasedOrientedGaussCode n)
    (k : Fin (2 * n + 1)) (o : Bool) (ε : ℤˣ) :
    (D.insertKink k o ε).degree (Fin.last n) = 0 := by
  rw [(D.insertKink k o ε).degree_eq_if_isLeadLeft, intersectionIndex_insertKink_last]
  simp

/-- **Lemma 3.1(1) (new kink crossing)**: `u(c₀) = 0` for the crossing `c₀` created by an
`Ω₁a` or `Ω₁b` move. -/
theorem coloringNumber_insertKink_last (D : BasedOrientedGaussCode n)
    (k : Fin (2 * n + 1)) (o : Bool) (ε : ℤˣ) :
    coloringNumber (D.insertKink k o ε) (Fin.last n) = 0 := by
  rw [coloringNumber_eq_degree_mul_sign, degree_insertKink_last, zero_mul]

theorem intersectionIndex_insertKink_castSucc (D : BasedOrientedGaussCode n)
    (k : Fin (2 * n + 1)) (o : Bool) (ε : ℤˣ) (c : Fin n) :
    (D.insertKink k o ε).intersectionIndex c.castSucc = D.intersectionIndex c := by
  simp only [intersectionIndex_def, leadOutFinset_def, leadInFinset_def, Finset.sum_filter,
    Fin.sum_univ_castSucc]
  simp only [not_pointsOutOfLead_insertKink_castSucc_last,
    not_pointsIntoLead_insertKink_castSucc_last, ↓reduceIte, add_zero,
    pointsOutOfLead_insertKink_castSucc, pointsIntoLead_insertKink_castSucc,
    sign_insertKink_castSucc]

theorem degree_insertKink_castSucc (D : BasedOrientedGaussCode n)
    (k : Fin (2 * n + 1)) (o : Bool) (ε : ℤˣ) (c : Fin n) :
    (D.insertKink k o ε).degree c.castSucc = D.degree c := by
  rw [(D.insertKink k o ε).degree_eq_if_isLeadLeft, D.degree_eq_if_isLeadLeft,
    isLeadLeft_insertKink_castSucc, intersectionIndex_insertKink_castSucc]

/-- **Lemma 3.1(1) (untouched crossings)**: every crossing `c` not involved in an `Ω₁a`/`Ω₁b` move
preserves its coloring number `u(c)`. -/
theorem coloringNumber_insertKink_castSucc (D : BasedOrientedGaussCode n)
    (k : Fin (2 * n + 1)) (o : Bool) (ε : ℤˣ) (c : Fin n) :
    coloringNumber (D.insertKink k o ε) c.castSucc = coloringNumber D c := by
  rw [coloringNumber_eq_degree_mul_sign, coloringNumber_eq_degree_mul_sign,
    degree_insertKink_castSucc, sign_insertKink_castSucc]

end Omega1

/-! ### `Ω₂a` Move Laws (Lemma 3.1(2)) -/

namespace Omega2aWitness

variable {D : BasedOrientedGaussCode n} {D' : BasedOrientedGaussCode (n + 2)}
  (w : Omega2aWitness D D')

theorem overVisit_c₁ : D'.overVisit w.c₁ = ⟨w.p, Nat.lt_of_succ_lt w.hp⟩ :=
  overVisit_eq_of_visit_of_over w.visit_p w.over_p

theorem overVisit_c₂ : D'.overVisit w.c₂ = ⟨w.p + 1, w.hp⟩ :=
  overVisit_eq_of_visit_of_over w.visit_p1 w.over_p1

theorem underVisit_c₁ : D'.underVisit w.c₁ = ⟨w.q, Nat.lt_of_succ_lt w.hq⟩ :=
  underVisit_eq_of_visit_of_not_over w.visit_q w.over_q

theorem underVisit_c₂ : D'.underVisit w.c₂ = ⟨w.q + 1, w.hq⟩ :=
  underVisit_eq_of_visit_of_not_over w.visit_q1 w.over_q1

theorem sign_c₁_add_sign_c₂ :
    ((D'.sign w.c₁ : ℤˣ) : ℤ) + ((D'.sign w.c₂ : ℤˣ) : ℤ) = 0 := by
  rw [w.sign_c₂, Units.val_neg, add_neg_cancel]

theorem overVisit_emb (c : Fin n) :
    D'.overVisit (w.crossEmb c) = w.visitEmb (D.overVisit c) :=
  overVisit_eq_of_visit_of_over
    (by rw [w.visit_emb, D.visit_overVisit]) (by rw [w.over_emb, D.over_overVisit])

theorem underVisit_emb (c : Fin n) :
    D'.underVisit (w.crossEmb c) = w.visitEmb (D.underVisit c) :=
  underVisit_eq_of_visit_of_not_over
    (by rw [w.visit_emb, D.visit_underVisit]) (by rw [w.over_emb, D.over_underVisit])

theorem firstVisit_emb (c : Fin n) :
    D'.firstVisit (w.crossEmb c) = w.visitEmb (D.firstVisit c) := by
  rw [firstVisit_def, firstVisit_def, w.overVisit_emb, w.underVisit_emb,
    w.visitEmb.monotone.map_min]

theorem secondVisit_emb (c : Fin n) :
    D'.secondVisit (w.crossEmb c) = w.visitEmb (D.secondVisit c) := by
  rw [secondVisit_def, secondVisit_def, w.overVisit_emb, w.underVisit_emb,
    w.visitEmb.monotone.map_max]

theorem visitEmb_ne (i : Fin (2 * n)) :
    (w.visitEmb i).val ≠ w.p ∧ (w.visitEmb i).val ≠ w.p + 1 ∧
    (w.visitEmb i).val ≠ w.q ∧ (w.visitEmb i).val ≠ w.q + 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have hv := congrArg D'.visit (Fin.ext h : w.visitEmb i = ⟨w.p, Nat.lt_of_succ_lt w.hp⟩)
    rw [w.visit_emb, w.visit_p] at hv
    exact w.c₁_notMem ⟨D.visit i, hv⟩
  · intro h
    have hv := congrArg D'.visit (Fin.ext h : w.visitEmb i = ⟨w.p + 1, w.hp⟩)
    rw [w.visit_emb, w.visit_p1] at hv
    exact w.c₂_notMem ⟨D.visit i, hv⟩
  · intro h
    have hv := congrArg D'.visit (Fin.ext h : w.visitEmb i = ⟨w.q, Nat.lt_of_succ_lt w.hq⟩)
    rw [w.visit_emb, w.visit_q] at hv
    exact w.c₁_notMem ⟨D.visit i, hv⟩
  · intro h
    have hv := congrArg D'.visit (Fin.ext h : w.visitEmb i = ⟨w.q + 1, w.hq⟩)
    rw [w.visit_emb, w.visit_q1] at hv
    exact w.c₂_notMem ⟨D.visit i, hv⟩

theorem isLeadLeft_c₁_eq_c₂ : D'.isLeadLeft w.c₁ = D'.isLeadLeft w.c₂ := by
  simp only [isLeadLeft_def, w.overVisit_c₁, w.underVisit_c₁,
    w.overVisit_c₂, w.underVisit_c₂, Fin.lt_def, decide_eq_decide]
  rcases w.disjoint_pq with h | h <;> omega

theorem isLeadLeft_emb (c : Fin n) :
    D'.isLeadLeft (w.crossEmb c) = D.isLeadLeft c := by
  simp only [isLeadLeft_def, w.overVisit_emb, w.underVisit_emb, w.visitEmb.lt_iff_lt]

theorem sum_eq {M : Type*} [AddCommMonoid M] (f : Fin (n + 2) → M) :
    ∑ c : Fin (n + 2), f c = f w.c₁ + f w.c₂ + ∑ c : Fin n, f (w.crossEmb c) := by
  let S : Finset (Fin (n + 2)) := insert w.c₁ (insert w.c₂ (Finset.univ.map w.crossEmb))
  have h1' : w.c₁ ∉ insert w.c₂ (Finset.univ.map w.crossEmb) := by
    simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_univ, true_and, not_or]
    exact ⟨w.c₁_ne_c₂, fun ⟨a, ha⟩ => w.c₁_notMem ⟨a, ha⟩⟩
  have h2' : w.c₂ ∉ Finset.univ.map w.crossEmb := by
    simp only [Finset.mem_map, Finset.mem_univ, true_and]
    exact fun ⟨a, ha⟩ => w.c₂_notMem ⟨a, ha⟩
  have huniv : Finset.univ = S := by
    symm
    refine Finset.eq_univ_of_card S ?_
    rw [Finset.card_insert_of_notMem h1', Finset.card_insert_of_notMem h2',
      Finset.card_map, Finset.card_fin, Fintype.card_fin]
  rw [huniv, Finset.sum_insert h1', Finset.sum_insert h2', Finset.sum_map, add_assoc]

theorem pointsIntoLead_emb (c e : Fin n) :
    D'.pointsIntoLead (w.crossEmb c) (w.crossEmb e) ↔ D.pointsIntoLead c e := by
  simp only [pointsIntoLead_def, inInterior_def, inExterior_def, w.firstVisit_emb,
    w.secondVisit_emb, w.overVisit_emb, w.underVisit_emb, w.visitEmb.lt_iff_lt]

theorem pointsOutOfLead_emb (c e : Fin n) :
    D'.pointsOutOfLead (w.crossEmb c) (w.crossEmb e) ↔ D.pointsOutOfLead c e := by
  simp only [pointsOutOfLead_def, inInterior_def, inExterior_def, w.firstVisit_emb,
    w.secondVisit_emb, w.overVisit_emb, w.underVisit_emb, w.visitEmb.lt_iff_lt]

theorem pointsRight_emb (c e : Fin n) :
    D'.pointsRight (w.crossEmb c) (w.crossEmb e) ↔ D.pointsRight c e := by
  simp only [pointsRight_def, w.isLeadLeft_emb, w.pointsOutOfLead_emb, w.pointsIntoLead_emb]

theorem pointsLeft_emb (c e : Fin n) :
    D'.pointsLeft (w.crossEmb c) (w.crossEmb e) ↔ D.pointsLeft c e := by
  simp only [pointsLeft_def, w.isLeadLeft_emb, w.pointsOutOfLead_emb, w.pointsIntoLead_emb]

theorem pointsIntoLead_emb_c₁_iff_c₂ (c : Fin n) :
    D'.pointsIntoLead (w.crossEmb c) w.c₁ ↔ D'.pointsIntoLead (w.crossEmb c) w.c₂ := by
  have h1 := w.visitEmb_ne (D.firstVisit c)
  have h2 := w.visitEmb_ne (D.secondVisit c)
  simp only [pointsIntoLead_def, inInterior_def, inExterior_def, w.firstVisit_emb,
    w.secondVisit_emb, w.overVisit_c₁, w.underVisit_c₁, w.overVisit_c₂, w.underVisit_c₂,
    Fin.lt_def]
  omega

theorem pointsOutOfLead_emb_c₁_iff_c₂ (c : Fin n) :
    D'.pointsOutOfLead (w.crossEmb c) w.c₁ ↔ D'.pointsOutOfLead (w.crossEmb c) w.c₂ := by
  have h1 := w.visitEmb_ne (D.firstVisit c)
  have h2 := w.visitEmb_ne (D.secondVisit c)
  simp only [pointsOutOfLead_def, inInterior_def, inExterior_def, w.firstVisit_emb,
    w.secondVisit_emb, w.overVisit_c₁, w.underVisit_c₁, w.overVisit_c₂, w.underVisit_c₂,
    Fin.lt_def]
  omega

theorem pointsRight_emb_c₁_iff_c₂ (c : Fin n) :
    D'.pointsRight (w.crossEmb c) w.c₁ ↔ D'.pointsRight (w.crossEmb c) w.c₂ := by
  simp only [pointsRight_def, w.pointsOutOfLead_emb_c₁_iff_c₂, w.pointsIntoLead_emb_c₁_iff_c₂]

theorem pointsLeft_emb_c₁_iff_c₂ (c : Fin n) :
    D'.pointsLeft (w.crossEmb c) w.c₁ ↔ D'.pointsLeft (w.crossEmb c) w.c₂ := by
  simp only [pointsLeft_def, w.pointsOutOfLead_emb_c₁_iff_c₂, w.pointsIntoLead_emb_c₁_iff_c₂]

theorem pointsIntoLead_c₁_emb_iff_c₂ (e : Fin n) :
    D'.pointsIntoLead w.c₁ (w.crossEmb e) ↔ D'.pointsIntoLead w.c₂ (w.crossEmb e) := by
  have ho := w.visitEmb_ne (D.overVisit e)
  have hu := w.visitEmb_ne (D.underVisit e)
  have hp0 : w.p < 2 * (n + 2) := Nat.lt_of_succ_lt w.hp
  have hq0 : w.q < 2 * (n + 2) := Nat.lt_of_succ_lt w.hq
  simp only [pointsIntoLead_def, inInterior_def, inExterior_def, firstVisit_def, secondVisit_def,
    w.overVisit_c₁, w.underVisit_c₁, w.overVisit_c₂, w.underVisit_c₂,
    w.overVisit_emb, w.underVisit_emb]
  rcases w.disjoint_pq with hpq | hqp
  · have hm1 : min (⟨w.p, hp0⟩ : Fin (2 * (n + 2))) ⟨w.q, hq0⟩ = ⟨w.p, hp0⟩ :=
      min_eq_left (by change w.p ≤ w.q; omega)
    have hM1 : max (⟨w.p, hp0⟩ : Fin (2 * (n + 2))) ⟨w.q, hq0⟩ = ⟨w.q, hq0⟩ :=
      max_eq_right (by change w.p ≤ w.q; omega)
    have hm2 : min (⟨w.p + 1, w.hp⟩ : Fin (2 * (n + 2))) ⟨w.q + 1, w.hq⟩ = ⟨w.p + 1, w.hp⟩ :=
      min_eq_left (by change w.p + 1 ≤ w.q + 1; omega)
    have hM2 : max (⟨w.p + 1, w.hp⟩ : Fin (2 * (n + 2))) ⟨w.q + 1, w.hq⟩ = ⟨w.q + 1, w.hq⟩ :=
      max_eq_right (by change w.p + 1 ≤ w.q + 1; omega)
    rw [hm1, hM1, hm2, hM2]
    simp only [Fin.lt_def]
    omega
  · have hm1 : min (⟨w.p, hp0⟩ : Fin (2 * (n + 2))) ⟨w.q, hq0⟩ = ⟨w.q, hq0⟩ :=
      min_eq_right (by change w.q ≤ w.p; omega)
    have hM1 : max (⟨w.p, hp0⟩ : Fin (2 * (n + 2))) ⟨w.q, hq0⟩ = ⟨w.p, hp0⟩ :=
      max_eq_left (by change w.q ≤ w.p; omega)
    have hm2 : min (⟨w.p + 1, w.hp⟩ : Fin (2 * (n + 2))) ⟨w.q + 1, w.hq⟩ = ⟨w.q + 1, w.hq⟩ :=
      min_eq_right (by change w.q + 1 ≤ w.p + 1; omega)
    have hM2 : max (⟨w.p + 1, w.hp⟩ : Fin (2 * (n + 2))) ⟨w.q + 1, w.hq⟩ = ⟨w.p + 1, w.hp⟩ :=
      max_eq_left (by change w.q + 1 ≤ w.p + 1; omega)
    rw [hm1, hM1, hm2, hM2]
    simp only [Fin.lt_def]
    omega

theorem pointsOutOfLead_c₁_emb_iff_c₂ (e : Fin n) :
    D'.pointsOutOfLead w.c₁ (w.crossEmb e) ↔ D'.pointsOutOfLead w.c₂ (w.crossEmb e) := by
  have ho := w.visitEmb_ne (D.overVisit e)
  have hu := w.visitEmb_ne (D.underVisit e)
  have hp0 : w.p < 2 * (n + 2) := Nat.lt_of_succ_lt w.hp
  have hq0 : w.q < 2 * (n + 2) := Nat.lt_of_succ_lt w.hq
  simp only [pointsOutOfLead_def, inInterior_def, inExterior_def, firstVisit_def, secondVisit_def,
    w.overVisit_c₁, w.underVisit_c₁, w.overVisit_c₂, w.underVisit_c₂,
    w.overVisit_emb, w.underVisit_emb]
  rcases w.disjoint_pq with hpq | hqp
  · have hm1 : min (⟨w.p, hp0⟩ : Fin (2 * (n + 2))) ⟨w.q, hq0⟩ = ⟨w.p, hp0⟩ :=
      min_eq_left (by change w.p ≤ w.q; omega)
    have hM1 : max (⟨w.p, hp0⟩ : Fin (2 * (n + 2))) ⟨w.q, hq0⟩ = ⟨w.q, hq0⟩ :=
      max_eq_right (by change w.p ≤ w.q; omega)
    have hm2 : min (⟨w.p + 1, w.hp⟩ : Fin (2 * (n + 2))) ⟨w.q + 1, w.hq⟩ = ⟨w.p + 1, w.hp⟩ :=
      min_eq_left (by change w.p + 1 ≤ w.q + 1; omega)
    have hM2 : max (⟨w.p + 1, w.hp⟩ : Fin (2 * (n + 2))) ⟨w.q + 1, w.hq⟩ = ⟨w.q + 1, w.hq⟩ :=
      max_eq_right (by change w.p + 1 ≤ w.q + 1; omega)
    rw [hm1, hM1, hm2, hM2]
    simp only [Fin.lt_def]
    omega
  · have hm1 : min (⟨w.p, hp0⟩ : Fin (2 * (n + 2))) ⟨w.q, hq0⟩ = ⟨w.q, hq0⟩ :=
      min_eq_right (by change w.q ≤ w.p; omega)
    have hM1 : max (⟨w.p, hp0⟩ : Fin (2 * (n + 2))) ⟨w.q, hq0⟩ = ⟨w.p, hp0⟩ :=
      max_eq_left (by change w.q ≤ w.p; omega)
    have hm2 : min (⟨w.p + 1, w.hp⟩ : Fin (2 * (n + 2))) ⟨w.q + 1, w.hq⟩ = ⟨w.q + 1, w.hq⟩ :=
      min_eq_right (by change w.q + 1 ≤ w.p + 1; omega)
    have hM2 : max (⟨w.p + 1, w.hp⟩ : Fin (2 * (n + 2))) ⟨w.q + 1, w.hq⟩ = ⟨w.p + 1, w.hp⟩ :=
      max_eq_left (by change w.q + 1 ≤ w.p + 1; omega)
    rw [hm1, hM1, hm2, hM2]
    simp only [Fin.lt_def]
    omega

theorem pointsRight_c₁_emb_iff_c₂ (e : Fin n) :
    D'.pointsRight w.c₁ (w.crossEmb e) ↔ D'.pointsRight w.c₂ (w.crossEmb e) := by
  simp only [pointsRight_def, w.isLeadLeft_c₁_eq_c₂,
    w.pointsOutOfLead_c₁_emb_iff_c₂, w.pointsIntoLead_c₁_emb_iff_c₂]

theorem pointsLeft_c₁_emb_iff_c₂ (e : Fin n) :
    D'.pointsLeft w.c₁ (w.crossEmb e) ↔ D'.pointsLeft w.c₂ (w.crossEmb e) := by
  simp only [pointsLeft_def, w.isLeadLeft_c₁_eq_c₂,
    w.pointsOutOfLead_c₁_emb_iff_c₂, w.pointsIntoLead_c₁_emb_iff_c₂]

theorem pointsLeft_c₁_c₂ : D'.pointsLeft w.c₁ w.c₂ := by
  have hp0 : w.p < 2 * (n + 2) := Nat.lt_of_succ_lt w.hp
  have hq0 : w.q < 2 * (n + 2) := Nat.lt_of_succ_lt w.hq
  simp only [pointsLeft_def, isLeadLeft_def, pointsIntoLead_def, pointsOutOfLead_def,
    inInterior_def, inExterior_def, firstVisit_def, secondVisit_def,
    w.overVisit_c₁, w.underVisit_c₁, w.overVisit_c₂, w.underVisit_c₂]
  rcases w.disjoint_pq with hpq | hqp
  · have hlt : (⟨w.p, hp0⟩ : Fin (2 * (n + 2))) < ⟨w.q, hq0⟩ := by
      simp only [Fin.lt_def]; omega
    simp only [hlt, decide_true, ↓reduceIte, min_eq_left hlt.le, max_eq_right hlt.le, Fin.lt_def]
    omega
  · have hnot : ¬ ((⟨w.p, hp0⟩ : Fin (2 * (n + 2))) < ⟨w.q, hq0⟩) := by
      simp only [Fin.lt_def]; omega
    have hle : (⟨w.q, hq0⟩ : Fin (2 * (n + 2))) ≤ ⟨w.p, hp0⟩ := by
      change w.q ≤ w.p; omega
    simp only [hnot, decide_false, Bool.false_eq_true, ↓reduceIte, min_eq_right hle,
      max_eq_left hle, Fin.lt_def]
    omega

theorem pointsRight_c₂_c₁ : D'.pointsRight w.c₂ w.c₁ :=
  (D'.pointsRight_iff_pointsLeft w.c₂ w.c₁).mpr w.pointsLeft_c₁_c₂

theorem not_pointsRight_c₁_c₂ : ¬ D'.pointsRight w.c₁ w.c₂ :=
  fun h => D'.not_pointsLeft_of_pointsRight h w.pointsLeft_c₁_c₂

theorem not_pointsLeft_c₂_c₁ : ¬ D'.pointsLeft w.c₂ w.c₁ :=
  D'.not_pointsLeft_of_pointsRight w.pointsRight_c₂_c₁

theorem degree_emb (c : Fin n) : D'.degree (w.crossEmb c) = D.degree c := by
  rw [D'.degree_eq_sum_sign, D.degree_eq_sum_sign]
  simp only [rightFinset_def, leftFinset_def, Finset.sum_filter]
  rw [w.sum_eq, w.sum_eq]
  simp only [w.sign_c₂, Units.val_neg, w.pointsRight_emb_c₁_iff_c₂,
    w.pointsLeft_emb_c₁_iff_c₂, w.pointsRight_emb, w.pointsLeft_emb, w.sign_emb]
  split_ifs <;> ring

theorem intersectionIndex_emb (c : Fin n) :
    D'.intersectionIndex (w.crossEmb c) = D.intersectionIndex c := by
  have hd := w.degree_emb c
  rw [D'.degree_eq_if_isLeadLeft, D.degree_eq_if_isLeadLeft, w.isLeadLeft_emb] at hd
  cases h : D.isLeadLeft c <;> simp [h] at hd <;> omega

/-- **Lemma 3.1(2) (untouched crossings)**: every crossing `c` not involved in an `Ω₂a` move
preserves `u(c)`. -/
theorem coloringNumber_emb (c : Fin n) :
    coloringNumber D' (w.crossEmb c) = coloringNumber D c := by
  rw [coloringNumber_eq_degree_mul_sign, coloringNumber_eq_degree_mul_sign,
    w.degree_emb, w.sign_emb]

theorem degree_c₁_eq_c₂ : D'.degree w.c₁ = D'.degree w.c₂ := by
  rw [D'.degree_eq_sum_sign, D'.degree_eq_sum_sign]
  simp only [rightFinset_def, leftFinset_def, Finset.sum_filter]
  rw [w.sum_eq, w.sum_eq, w.sum_eq, w.sum_eq]
  simp only [D'.not_pointsRight_self, D'.not_pointsLeft_self,
    w.pointsLeft_c₁_c₂, w.not_pointsRight_c₁_c₂,
    w.pointsRight_c₂_c₁, w.not_pointsLeft_c₂_c₁,
    w.pointsRight_c₁_emb_iff_c₂, w.pointsLeft_c₁_emb_iff_c₂,
    w.sign_c₂, Units.val_neg, ↓reduceIte]
  ring

theorem intersectionIndex_c₁_eq_c₂ :
    D'.intersectionIndex w.c₁ = D'.intersectionIndex w.c₂ := by
  have hd := w.degree_c₁_eq_c₂
  rw [D'.degree_eq_if_isLeadLeft, D'.degree_eq_if_isLeadLeft, w.isLeadLeft_c₁_eq_c₂] at hd
  cases h : D'.isLeadLeft w.c₂ <;> simp [h] at hd <;> omega

/-- **Lemma 3.1(2) (new crossings)**: the two crossings `c₁, c₂` created by an `Ω₂a` move have
opposite coloring numbers `u(c₁) + u(c₂) = 0`. -/
theorem coloringNumber_c₁_add_c₂ :
    coloringNumber D' w.c₁ + coloringNumber D' w.c₂ = 0 := by
  rw [coloringNumber_eq_degree_mul_sign, coloringNumber_eq_degree_mul_sign,
    w.degree_c₁_eq_c₂, w.sign_c₂]
  simp

end Omega2aWitness

/-! ### `Ω₃a` Move Laws (Lemma 3.1(3)) -/

namespace Omega3aWitness

variable {D D' : BasedOrientedGaussCode n} (w : Omega3aWitness D D')

theorem overVisit_c₁_D : D.overVisit w.c₁ = ⟨w.q, Nat.lt_of_succ_lt w.hq⟩ :=
  overVisit_eq_of_visit_of_over w.visit_D_q w.over_D_q

theorem underVisit_c₁_D : D.underVisit w.c₁ = ⟨w.r + 1, w.hr⟩ :=
  underVisit_eq_of_visit_of_not_over w.visit_D_r1 w.over_D_r1

theorem overVisit_c₂_D : D.overVisit w.c₂ = ⟨w.p + 1, w.hp⟩ :=
  overVisit_eq_of_visit_of_over w.visit_D_p1 w.over_D_p1

theorem underVisit_c₂_D : D.underVisit w.c₂ = ⟨w.r, Nat.lt_of_succ_lt w.hr⟩ :=
  underVisit_eq_of_visit_of_not_over w.visit_D_r w.over_D_r

theorem overVisit_c₃_D : D.overVisit w.c₃ = ⟨w.p, Nat.lt_of_succ_lt w.hp⟩ :=
  overVisit_eq_of_visit_of_over w.visit_D_p w.over_D_p

theorem underVisit_c₃_D : D.underVisit w.c₃ = ⟨w.q + 1, w.hq⟩ :=
  underVisit_eq_of_visit_of_not_over w.visit_D_q1 w.over_D_q1

theorem overVisit_c₁_D' : D'.overVisit w.c₁ = ⟨w.q + 1, w.hq⟩ :=
  overVisit_eq_of_visit_of_over w.visit_D'_q1 w.over_D'_q1

theorem underVisit_c₁_D' : D'.underVisit w.c₁ = ⟨w.r, Nat.lt_of_succ_lt w.hr⟩ :=
  underVisit_eq_of_visit_of_not_over w.visit_D'_r w.over_D'_r

theorem overVisit_c₂_D' : D'.overVisit w.c₂ = ⟨w.p, Nat.lt_of_succ_lt w.hp⟩ :=
  overVisit_eq_of_visit_of_over w.visit_D'_p w.over_D'_p

theorem underVisit_c₂_D' : D'.underVisit w.c₂ = ⟨w.r + 1, w.hr⟩ :=
  underVisit_eq_of_visit_of_not_over w.visit_D'_r1 w.over_D'_r1

theorem overVisit_c₃_D' : D'.overVisit w.c₃ = ⟨w.p + 1, w.hp⟩ :=
  overVisit_eq_of_visit_of_over w.visit_D'_p1 w.over_D'_p1

theorem underVisit_c₃_D' : D'.underVisit w.c₃ = ⟨w.q, Nat.lt_of_succ_lt w.hq⟩ :=
  underVisit_eq_of_visit_of_not_over w.visit_D'_q w.over_D'_q

theorem visit_ne_local {i : Fin (2 * n)} (h1 : D.visit i ≠ w.c₁)
    (h2 : D.visit i ≠ w.c₂) (h3 : D.visit i ≠ w.c₃) :
    i.val ≠ w.p ∧ i.val ≠ w.p + 1 ∧ i.val ≠ w.q ∧ i.val ≠ w.q + 1 ∧
      i.val ≠ w.r ∧ i.val ≠ w.r + 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h
  · exact h3 (by rw [show i = ⟨w.p, Nat.lt_of_succ_lt w.hp⟩ from Fin.ext h, w.visit_D_p])
  · exact h2 (by rw [show i = ⟨w.p + 1, w.hp⟩ from Fin.ext h, w.visit_D_p1])
  · exact h1 (by rw [show i = ⟨w.q, Nat.lt_of_succ_lt w.hq⟩ from Fin.ext h, w.visit_D_q])
  · exact h3 (by rw [show i = ⟨w.q + 1, w.hq⟩ from Fin.ext h, w.visit_D_q1])
  · exact h2 (by rw [show i = ⟨w.r, Nat.lt_of_succ_lt w.hr⟩ from Fin.ext h, w.visit_D_r])
  · exact h1 (by rw [show i = ⟨w.r + 1, w.hr⟩ from Fin.ext h, w.visit_D_r1])

theorem overVisit_other {c : Fin n} (h1 : c ≠ w.c₁) (h2 : c ≠ w.c₂) (h3 : c ≠ w.c₃) :
    D'.overVisit c = D.overVisit c := by
  have hne := w.visit_ne_local (i := D.overVisit c)
    (by simp [h1]) (by simp [h2]) (by simp [h3])
  exact overVisit_eq_of_visit_of_over
    (by rw [w.visit_other _ hne.1 hne.2.1 hne.2.2.1 hne.2.2.2.1 hne.2.2.2.2.1 hne.2.2.2.2.2,
      D.visit_overVisit])
    (by rw [w.over_other _ hne.1 hne.2.1 hne.2.2.1 hne.2.2.2.1 hne.2.2.2.2.1 hne.2.2.2.2.2,
      D.over_overVisit])

theorem underVisit_other {c : Fin n} (h1 : c ≠ w.c₁) (h2 : c ≠ w.c₂) (h3 : c ≠ w.c₃) :
    D'.underVisit c = D.underVisit c := by
  have hne := w.visit_ne_local (i := D.underVisit c)
    (by simp [h1]) (by simp [h2]) (by simp [h3])
  exact underVisit_eq_of_visit_of_not_over
    (by rw [w.visit_other _ hne.1 hne.2.1 hne.2.2.1 hne.2.2.2.1 hne.2.2.2.2.1 hne.2.2.2.2.2,
      D.visit_underVisit])
    (by rw [w.over_other _ hne.1 hne.2.1 hne.2.2.1 hne.2.2.2.1 hne.2.2.2.2.1 hne.2.2.2.2.2,
      D.over_underVisit])

include w in
theorem isLeadLeft_eq (c : Fin n) : D'.isLeadLeft c = D.isLeadLeft c := by
  by_cases h1 : c = w.c₁
  · subst h1
    simp only [isLeadLeft_def, w.overVisit_c₁_D, w.underVisit_c₁_D,
      w.overVisit_c₁_D', w.underVisit_c₁_D', Fin.lt_def]
    rcases w.disjoint_qr with h | h <;> simp [show w.q + 1 < w.r ↔ w.q < w.r + 1 by omega]
  · by_cases h2 : c = w.c₂
    · subst h2
      simp only [isLeadLeft_def, w.overVisit_c₂_D, w.underVisit_c₂_D,
        w.overVisit_c₂_D', w.underVisit_c₂_D', Fin.lt_def]
      rcases w.disjoint_pr with h | h <;> simp [show w.p < w.r + 1 ↔ w.p + 1 < w.r by omega]
    · by_cases h3 : c = w.c₃
      · subst h3
        simp only [isLeadLeft_def, w.overVisit_c₃_D, w.underVisit_c₃_D,
          w.overVisit_c₃_D', w.underVisit_c₃_D', Fin.lt_def]
        rcases w.disjoint_pq with h | h <;> simp [show w.p + 1 < w.q ↔ w.p < w.q + 1 by omega]
      · simp only [isLeadLeft_def, w.overVisit_other h1 h2 h3, w.underVisit_other h1 h2 h3]

private theorem inInterior_other_adj {c : Fin n} (h1 : c ≠ w.c₁) (h2 : c ≠ w.c₂)
    (h3 : c ≠ w.c₃) (x y : Fin (2 * n))
    (hadj : (x.val = w.p ∧ y.val = w.p + 1) ∨ (x.val = w.q ∧ y.val = w.q + 1) ∨
      (x.val = w.r ∧ y.val = w.r + 1) ∨ (y.val = w.p ∧ x.val = w.p + 1) ∨
      (y.val = w.q ∧ x.val = w.q + 1) ∨ (y.val = w.r ∧ x.val = w.r + 1)) :
    (D'.inInterior c x ↔ D.inInterior c y) ∧ (D'.inExterior c x ↔ D.inExterior c y) := by
  have hne1 := w.visit_ne_local (i := D.firstVisit c)
    (by simp [h1]) (by simp [h2]) (by simp [h3])
  have hne2 := w.visit_ne_local (i := D.secondVisit c)
    (by simp [h1]) (by simp [h2]) (by simp [h3])
  have hf : D'.firstVisit c = D.firstVisit c := by
    rw [firstVisit_def, firstVisit_def, w.overVisit_other h1 h2 h3, w.underVisit_other h1 h2 h3]
  have hs : D'.secondVisit c = D.secondVisit c := by
    rw [secondVisit_def, secondVisit_def, w.overVisit_other h1 h2 h3, w.underVisit_other h1 h2 h3]
  simp only [inInterior_def, inExterior_def, hf, hs, Fin.lt_def]
  rcases hadj with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hy, hx⟩ | ⟨hy, hx⟩ | ⟨hy, hx⟩ <;> omega

theorem pointsRight_other (c e : Fin n)
    (hc1 : c ≠ w.c₁) (hc2 : c ≠ w.c₂) (hc3 : c ≠ w.c₃) :
    D'.pointsRight c e ↔ D.pointsRight c e := by
  have hfl := w.isLeadLeft_eq c
  by_cases he1 : e = w.c₁
  · subst he1
    have ho := w.inInterior_other_adj hc1 hc2 hc3 (D'.overVisit w.c₁) (D.overVisit w.c₁)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp [w.overVisit_c₁_D],
        by simp [w.overVisit_c₁_D']⟩)))))
    have hu := w.inInterior_other_adj hc1 hc2 hc3 (D'.underVisit w.c₁) (D.underVisit w.c₁)
      (Or.inr (Or.inr (Or.inl ⟨by simp [w.underVisit_c₁_D'], by simp [w.underVisit_c₁_D]⟩)))
    simp only [pointsRight_def, pointsOutOfLead_def, pointsIntoLead_def, hfl,
      ho.1, ho.2, hu.1, hu.2]
  · by_cases he2 : e = w.c₂
    · subst he2
      have ho := w.inInterior_other_adj hc1 hc2 hc3 (D'.overVisit w.c₂) (D.overVisit w.c₂)
        (Or.inl ⟨by simp [w.overVisit_c₂_D'], by simp [w.overVisit_c₂_D]⟩)
      have hu := w.inInterior_other_adj hc1 hc2 hc3 (D'.underVisit w.c₂) (D.underVisit w.c₂)
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by simp [w.underVisit_c₂_D],
          by simp [w.underVisit_c₂_D']⟩)))))
      simp only [pointsRight_def, pointsOutOfLead_def, pointsIntoLead_def, hfl,
        ho.1, ho.2, hu.1, hu.2]
    · by_cases he3 : e = w.c₃
      · subst he3
        have ho := w.inInterior_other_adj hc1 hc2 hc3 (D'.overVisit w.c₃) (D.overVisit w.c₃)
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp [w.overVisit_c₃_D],
            by simp [w.overVisit_c₃_D']⟩))))
        have hu := w.inInterior_other_adj hc1 hc2 hc3 (D'.underVisit w.c₃) (D.underVisit w.c₃)
          (Or.inr (Or.inl ⟨by simp [w.underVisit_c₃_D'], by simp [w.underVisit_c₃_D]⟩))
        simp only [pointsRight_def, pointsOutOfLead_def, pointsIntoLead_def, hfl,
          ho.1, ho.2, hu.1, hu.2]
      · have hf : D'.firstVisit c = D.firstVisit c := by
          rw [firstVisit_def, firstVisit_def, w.overVisit_other hc1 hc2 hc3,
            w.underVisit_other hc1 hc2 hc3]
        have hs : D'.secondVisit c = D.secondVisit c := by
          rw [secondVisit_def, secondVisit_def, w.overVisit_other hc1 hc2 hc3,
            w.underVisit_other hc1 hc2 hc3]
        simp only [pointsRight_def, pointsOutOfLead_def, pointsIntoLead_def,
          inInterior_def, inExterior_def, hfl, hf, hs,
          w.overVisit_other he1 he2 he3, w.underVisit_other he1 he2 he3]

theorem pointsLeft_other (c e : Fin n)
    (hc1 : c ≠ w.c₁) (hc2 : c ≠ w.c₂) (hc3 : c ≠ w.c₃) :
    D'.pointsLeft c e ↔ D.pointsLeft c e := by
  have hfl := w.isLeadLeft_eq c
  by_cases he1 : e = w.c₁
  · subst he1
    have ho := w.inInterior_other_adj hc1 hc2 hc3 (D'.overVisit w.c₁) (D.overVisit w.c₁)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp [w.overVisit_c₁_D],
        by simp [w.overVisit_c₁_D']⟩)))))
    have hu := w.inInterior_other_adj hc1 hc2 hc3 (D'.underVisit w.c₁) (D.underVisit w.c₁)
      (Or.inr (Or.inr (Or.inl ⟨by simp [w.underVisit_c₁_D'], by simp [w.underVisit_c₁_D]⟩)))
    simp only [pointsLeft_def, pointsOutOfLead_def, pointsIntoLead_def, hfl,
      ho.1, ho.2, hu.1, hu.2]
  · by_cases he2 : e = w.c₂
    · subst he2
      have ho := w.inInterior_other_adj hc1 hc2 hc3 (D'.overVisit w.c₂) (D.overVisit w.c₂)
        (Or.inl ⟨by simp [w.overVisit_c₂_D'], by simp [w.overVisit_c₂_D]⟩)
      have hu := w.inInterior_other_adj hc1 hc2 hc3 (D'.underVisit w.c₂) (D.underVisit w.c₂)
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by simp [w.underVisit_c₂_D],
          by simp [w.underVisit_c₂_D']⟩)))))
      simp only [pointsLeft_def, pointsOutOfLead_def, pointsIntoLead_def, hfl,
        ho.1, ho.2, hu.1, hu.2]
    · by_cases he3 : e = w.c₃
      · subst he3
        have ho := w.inInterior_other_adj hc1 hc2 hc3 (D'.overVisit w.c₃) (D.overVisit w.c₃)
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp [w.overVisit_c₃_D],
            by simp [w.overVisit_c₃_D']⟩))))
        have hu := w.inInterior_other_adj hc1 hc2 hc3 (D'.underVisit w.c₃) (D.underVisit w.c₃)
          (Or.inr (Or.inl ⟨by simp [w.underVisit_c₃_D'], by simp [w.underVisit_c₃_D]⟩))
        simp only [pointsLeft_def, pointsOutOfLead_def, pointsIntoLead_def, hfl,
          ho.1, ho.2, hu.1, hu.2]
      · have hf : D'.firstVisit c = D.firstVisit c := by
          rw [firstVisit_def, firstVisit_def, w.overVisit_other hc1 hc2 hc3,
            w.underVisit_other hc1 hc2 hc3]
        have hs : D'.secondVisit c = D.secondVisit c := by
          rw [secondVisit_def, secondVisit_def, w.overVisit_other hc1 hc2 hc3,
            w.underVisit_other hc1 hc2 hc3]
        simp only [pointsLeft_def, pointsOutOfLead_def, pointsIntoLead_def,
          inInterior_def, inExterior_def, hfl, hf, hs,
          w.overVisit_other he1 he2 he3, w.underVisit_other he1 he2 he3]

theorem pointsRight_triple_other (c e : Fin n)
    (he1 : e ≠ w.c₁) (he2 : e ≠ w.c₂) (he3 : e ≠ w.c₃) :
    D'.pointsRight c e ↔ D.pointsRight c e := by
  rw [D'.pointsRight_iff_pointsLeft, D.pointsRight_iff_pointsLeft]
  exact w.pointsLeft_other e c he1 he2 he3

theorem pointsLeft_triple_other (c e : Fin n)
    (he1 : e ≠ w.c₁) (he2 : e ≠ w.c₂) (he3 : e ≠ w.c₃) :
    D'.pointsLeft c e ↔ D.pointsLeft c e := by
  rw [D'.pointsLeft_iff_pointsRight, D.pointsLeft_iff_pointsRight]
  exact w.pointsRight_other e c he1 he2 he3

private theorem pointsRight_iff_of_visits {D : BasedOrientedGaussCode n} {c e : Fin n}
    {oc uc oe ue : ℕ} (hoc : (D.overVisit c).val = oc) (huc : (D.underVisit c).val = uc)
    (hoe : (D.overVisit e).val = oe) (hue : (D.underVisit e).val = ue) :
    D.pointsRight c e ↔
      if oc < uc then (oe < oc ∨ uc < oe) ∧ (oc < ue ∧ ue < uc)
      else (uc < oe ∧ oe < oc) ∧ (ue < uc ∨ oc < ue) := by
  have hne : oc ≠ uc := by
    intro heq
    apply D.overVisit_ne_underVisit c
    ext; exact hoc.trans (heq.trans huc.symm)
  simp only [pointsRight_def, isLeadLeft_def, pointsOutOfLead_def, pointsIntoLead_def,
    inInterior_def, inExterior_def, firstVisit_def, secondVisit_def, Fin.lt_def, Fin.val_min,
    Fin.val_max, hoc, huc, hoe, hue, decide_eq_true_eq]
  split_ifs with hlt
  · rw [min_eq_left hlt.le, max_eq_right hlt.le]
  · have hle : uc ≤ oc := by omega
    rw [min_eq_right hle, max_eq_left hle]

private theorem pointsLeft_iff_of_visits {D : BasedOrientedGaussCode n} {c e : Fin n}
    {oc uc oe ue : ℕ} (hoc : (D.overVisit c).val = oc) (huc : (D.underVisit c).val = uc)
    (hoe : (D.overVisit e).val = oe) (hue : (D.underVisit e).val = ue) :
    D.pointsLeft c e ↔
      if oc < uc then (oc < oe ∧ oe < uc) ∧ (ue < oc ∨ uc < ue)
      else (oe < uc ∨ oc < oe) ∧ (uc < ue ∧ ue < oc) := by
  have hne : oc ≠ uc := by
    intro heq
    apply D.overVisit_ne_underVisit c
    ext; exact hoc.trans (heq.trans huc.symm)
  simp only [pointsLeft_def, isLeadLeft_def, pointsOutOfLead_def, pointsIntoLead_def,
    inInterior_def, inExterior_def, firstVisit_def, secondVisit_def, Fin.lt_def, Fin.val_min,
    Fin.val_max, hoc, huc, hoe, hue, decide_eq_true_eq]
  split_ifs with hlt
  · rw [min_eq_left hlt.le, max_eq_right hlt.le]
  · have hle : uc ≤ oc := by omega
    rw [min_eq_right hle, max_eq_left hle]

/-- **Exact cyclic strand-order dichotomy in `Ω₃a`** (Figure 16):
* For the 3 even cyclic orders of `(p, q, r)` (`p < q < r`, `q < r < p`, `r < p < q`):
  in `D`, all three pairs interlace with `c₂ ∈ r(c₁)`, `c₃ ∈ r(c₁)`, `c₃ ∈ r(c₂)`;
  in `D'`, no pair among `{c₁, c₂, c₃}` interlaces.
* For the 3 odd cyclic orders (`q < p < r`, `p < r < q`, `r < q < p`):
  in `D`, no pair among `{c₁, c₂, c₃}` interlaces;
  in `D'`, all three pairs interlace with `c₂ ∈ l(c₁)`, `c₃ ∈ l(c₁)`, `c₃ ∈ l(c₂)`. -/
theorem local_relations_dichotomy :
    ((D.pointsRight w.c₁ w.c₂ ∧ ¬ D.pointsLeft w.c₁ w.c₂ ∧
      D.pointsRight w.c₁ w.c₃ ∧ ¬ D.pointsLeft w.c₁ w.c₃ ∧
      D.pointsRight w.c₂ w.c₃ ∧ ¬ D.pointsLeft w.c₂ w.c₃) ∧
     (¬ D'.pointsRight w.c₁ w.c₂ ∧ ¬ D'.pointsLeft w.c₁ w.c₂ ∧
      ¬ D'.pointsRight w.c₁ w.c₃ ∧ ¬ D'.pointsLeft w.c₁ w.c₃ ∧
      ¬ D'.pointsRight w.c₂ w.c₃ ∧ ¬ D'.pointsLeft w.c₂ w.c₃)) ∨
    ((¬ D.pointsRight w.c₁ w.c₂ ∧ ¬ D.pointsLeft w.c₁ w.c₂ ∧
      ¬ D.pointsRight w.c₁ w.c₃ ∧ ¬ D.pointsLeft w.c₁ w.c₃ ∧
      ¬ D.pointsRight w.c₂ w.c₃ ∧ ¬ D.pointsLeft w.c₂ w.c₃) ∧
     (¬ D'.pointsRight w.c₁ w.c₂ ∧ D'.pointsLeft w.c₁ w.c₂ ∧
      ¬ D'.pointsRight w.c₁ w.c₃ ∧ D'.pointsLeft w.c₁ w.c₃ ∧
      ¬ D'.pointsRight w.c₂ w.c₃ ∧ D'.pointsLeft w.c₂ w.c₃)) := by
  have ho1D : (D.overVisit w.c₁).val = w.q := congrArg Fin.val w.overVisit_c₁_D
  have hu1D : (D.underVisit w.c₁).val = w.r + 1 := congrArg Fin.val w.underVisit_c₁_D
  have ho2D : (D.overVisit w.c₂).val = w.p + 1 := congrArg Fin.val w.overVisit_c₂_D
  have hu2D : (D.underVisit w.c₂).val = w.r := congrArg Fin.val w.underVisit_c₂_D
  have ho3D : (D.overVisit w.c₃).val = w.p := congrArg Fin.val w.overVisit_c₃_D
  have hu3D : (D.underVisit w.c₃).val = w.q + 1 := congrArg Fin.val w.underVisit_c₃_D
  have ho1D' : (D'.overVisit w.c₁).val = w.q + 1 := congrArg Fin.val w.overVisit_c₁_D'
  have hu1D' : (D'.underVisit w.c₁).val = w.r := congrArg Fin.val w.underVisit_c₁_D'
  have ho2D' : (D'.overVisit w.c₂).val = w.p := congrArg Fin.val w.overVisit_c₂_D'
  have hu2D' : (D'.underVisit w.c₂).val = w.r + 1 := congrArg Fin.val w.underVisit_c₂_D'
  have ho3D' : (D'.overVisit w.c₃).val = w.p + 1 := congrArg Fin.val w.overVisit_c₃_D'
  have hu3D' : (D'.underVisit w.c₃).val = w.q := congrArg Fin.val w.underVisit_c₃_D'
  rw [pointsRight_iff_of_visits ho1D hu1D ho2D hu2D, pointsLeft_iff_of_visits ho1D hu1D ho2D hu2D,
    pointsRight_iff_of_visits ho1D hu1D ho3D hu3D, pointsLeft_iff_of_visits ho1D hu1D ho3D hu3D,
    pointsRight_iff_of_visits ho2D hu2D ho3D hu3D, pointsLeft_iff_of_visits ho2D hu2D ho3D hu3D,
    pointsRight_iff_of_visits ho1D' hu1D' ho2D' hu2D',
    pointsLeft_iff_of_visits ho1D' hu1D' ho2D' hu2D',
    pointsRight_iff_of_visits ho1D' hu1D' ho3D' hu3D',
    pointsLeft_iff_of_visits ho1D' hu1D' ho3D' hu3D',
    pointsRight_iff_of_visits ho2D' hu2D' ho3D' hu3D',
    pointsLeft_iff_of_visits ho2D' hu2D' ho3D' hu3D']
  have hpq := w.disjoint_pq
  have hpr := w.disjoint_pr
  have hqr := w.disjoint_qr
  rcases hpq with hpq | hqp <;> rcases hpr with hpr | hrp <;> rcases hqr with hqr | hrq
  · left
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> (split_ifs <;> omega)
  · right
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> (split_ifs <;> omega)
  · omega
  · left
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> (split_ifs <;> omega)
  · right
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> (split_ifs <;> omega)
  · omega
  · left
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> (split_ifs <;> omega)
  · right
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> (split_ifs <;> omega)

theorem sum_split {M : Type*} [AddCommMonoid M] (f : Fin n → M) :
    ∑ c : Fin n, f c = f w.c₁ + f w.c₂ + f w.c₃ +
      ∑ c ∈ Finset.univ.filter (fun c => c ≠ w.c₁ ∧ c ≠ w.c₂ ∧ c ≠ w.c₃), f c := by
  let S : Finset (Fin n) := {w.c₁, w.c₂, w.c₃}
  have hdisj : Disjoint S (Finset.univ.filter fun c => c ≠ w.c₁ ∧ c ≠ w.c₂ ∧ c ≠ w.c₃) := by
    rw [Finset.disjoint_left]
    intro c hc
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not]
    rcases hc with rfl | rfl | rfl <;> tauto
  have huniv : S ∪ (Finset.univ.filter fun c => c ≠ w.c₁ ∧ c ≠ w.c₂ ∧ c ≠ w.c₃) = Finset.univ := by
    ext c
    simp only [Finset.mem_union, S, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
      Finset.mem_univ, true_and, iff_true]
    by_cases h1 : c = w.c₁ <;> by_cases h2 : c = w.c₂ <;> by_cases h3 : c = w.c₃ <;> tauto
  conv_lhs => rw [← huniv, Finset.sum_union hdisj]
  have h1 : w.c₁ ∉ ({w.c₂, w.c₃} : Finset (Fin n)) := by simp [w.c₁_ne_c₂, w.c₁_ne_c₃]
  have h2 : w.c₂ ∉ ({w.c₃} : Finset (Fin n)) := by simp [w.c₂_ne_c₃]
  simp only [S, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton, add_assoc]

include w in
theorem degree_eq (c : Fin n) : D'.degree c = D.degree c := by
  have hsign1 : D'.sign w.c₁ = 1 := by rw [w.sign_eq, w.sign_c₁]
  have hsign2 : D'.sign w.c₂ = -1 := by rw [w.sign_eq, w.sign_c₂]
  have hsign3 : D'.sign w.c₃ = 1 := by rw [w.sign_eq, w.sign_c₃]
  rw [D'.degree_eq_sum_sign, D.degree_eq_sum_sign]
  simp only [rightFinset_def, leftFinset_def, Finset.sum_filter]
  have hrest : ∀ x : Fin n,
      (∑ e ∈ Finset.univ.filter (fun e => e ≠ w.c₁ ∧ e ≠ w.c₂ ∧ e ≠ w.c₃),
        (if D'.pointsRight x e then ((D'.sign e : ℤˣ) : ℤ) else 0)) =
      (∑ e ∈ Finset.univ.filter (fun e => e ≠ w.c₁ ∧ e ≠ w.c₂ ∧ e ≠ w.c₃),
        (if D.pointsRight x e then ((D.sign e : ℤˣ) : ℤ) else 0)) ∧
      (∑ e ∈ Finset.univ.filter (fun e => e ≠ w.c₁ ∧ e ≠ w.c₂ ∧ e ≠ w.c₃),
        (if D'.pointsLeft x e then ((D'.sign e : ℤˣ) : ℤ) else 0)) =
      (∑ e ∈ Finset.univ.filter (fun e => e ≠ w.c₁ ∧ e ≠ w.c₂ ∧ e ≠ w.c₃),
        (if D.pointsLeft x e then ((D.sign e : ℤˣ) : ℤ) else 0)) := by
    intro x
    constructor <;> refine Finset.sum_congr rfl fun e he => ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      simp only [w.pointsRight_triple_other x e he.1 he.2.1 he.2.2, w.sign_eq]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      simp only [w.pointsLeft_triple_other x e he.1 he.2.1 he.2.2, w.sign_eq]
  rcases w.local_relations_dichotomy with ⟨hD, hD'⟩ | ⟨hD, hD'⟩
  · have hD21l : D.pointsLeft w.c₂ w.c₁ := (D.pointsLeft_iff_pointsRight w.c₂ w.c₁).mpr hD.1
    have hD21nr : ¬ D.pointsRight w.c₂ w.c₁ := fun h => D.not_pointsLeft_of_pointsRight h hD21l
    have hD31l : D.pointsLeft w.c₃ w.c₁ := (D.pointsLeft_iff_pointsRight w.c₃ w.c₁).mpr hD.2.2.1
    have hD31nr : ¬ D.pointsRight w.c₃ w.c₁ := fun h => D.not_pointsLeft_of_pointsRight h hD31l
    have hD32l : D.pointsLeft w.c₃ w.c₂ :=
      (D.pointsLeft_iff_pointsRight w.c₃ w.c₂).mpr hD.2.2.2.2.1
    have hD32nr : ¬ D.pointsRight w.c₃ w.c₂ := fun h => D.not_pointsLeft_of_pointsRight h hD32l
    have hD'21nr : ¬ D'.pointsRight w.c₂ w.c₁ := fun h =>
      hD'.2.1 ((D'.pointsLeft_iff_pointsRight w.c₁ w.c₂).mpr h)
    have hD'21nl : ¬ D'.pointsLeft w.c₂ w.c₁ := fun h =>
      hD'.1 ((D'.pointsRight_iff_pointsLeft w.c₁ w.c₂).mpr h)
    have hD'31nr : ¬ D'.pointsRight w.c₃ w.c₁ := fun h =>
      hD'.2.2.2.1 ((D'.pointsLeft_iff_pointsRight w.c₁ w.c₃).mpr h)
    have hD'31nl : ¬ D'.pointsLeft w.c₃ w.c₁ := fun h =>
      hD'.2.2.1 ((D'.pointsRight_iff_pointsLeft w.c₁ w.c₃).mpr h)
    have hD'32nr : ¬ D'.pointsRight w.c₃ w.c₂ := fun h =>
      hD'.2.2.2.2.2 ((D'.pointsLeft_iff_pointsRight w.c₂ w.c₃).mpr h)
    have hD'32nl : ¬ D'.pointsLeft w.c₃ w.c₂ := fun h =>
      hD'.2.2.2.2.1 ((D'.pointsRight_iff_pointsLeft w.c₂ w.c₃).mpr h)
    by_cases h1 : c = w.c₁
    · subst h1
      rw [w.sum_split, w.sum_split, w.sum_split, w.sum_split, (hrest w.c₁).1, (hrest w.c₁).2]
      simp only [D.not_pointsRight_self, D.not_pointsLeft_self, D'.not_pointsRight_self,
        D'.not_pointsLeft_self, hD.1, hD.2.1, hD.2.2.1, hD.2.2.2.1,
        hD'.1, hD'.2.1, hD'.2.2.1, hD'.2.2.2.1,
        w.sign_c₂, w.sign_c₃, ↓reduceIte,
        Units.val_one, Units.val_neg]
      ring
    · by_cases h2 : c = w.c₂
      · subst h2
        rw [w.sum_split, w.sum_split, w.sum_split, w.sum_split, (hrest w.c₂).1, (hrest w.c₂).2]
        simp only [D.not_pointsRight_self, D.not_pointsLeft_self, D'.not_pointsRight_self,
          D'.not_pointsLeft_self, hD21l, hD21nr, hD.2.2.2.2.1, hD.2.2.2.2.2,
          hD'21nr, hD'21nl, hD'.2.2.2.2.1, hD'.2.2.2.2.2,
          w.sign_c₁, w.sign_c₃, ↓reduceIte,
          Units.val_one]
        ring
      · by_cases h3 : c = w.c₃
        · subst h3
          rw [w.sum_split, w.sum_split, w.sum_split, w.sum_split, (hrest w.c₃).1, (hrest w.c₃).2]
          simp only [D.not_pointsRight_self, D.not_pointsLeft_self, D'.not_pointsRight_self,
            D'.not_pointsLeft_self, hD31l, hD31nr, hD32l, hD32nr,
            hD'31nr, hD'31nl, hD'32nr, hD'32nl,
            w.sign_c₁, w.sign_c₂, ↓reduceIte,
            Units.val_one, Units.val_neg]
          ring
        · congr 1 <;> refine Finset.sum_congr rfl fun e _ => ?_
          · simp only [w.pointsRight_other c e h1 h2 h3, w.sign_eq]
          · simp only [w.pointsLeft_other c e h1 h2 h3, w.sign_eq]
  · have hD21nr : ¬ D.pointsRight w.c₂ w.c₁ := fun h =>
      hD.2.1 ((D.pointsLeft_iff_pointsRight w.c₁ w.c₂).mpr h)
    have hD21nl : ¬ D.pointsLeft w.c₂ w.c₁ := fun h =>
      hD.1 ((D.pointsRight_iff_pointsLeft w.c₁ w.c₂).mpr h)
    have hD31nr : ¬ D.pointsRight w.c₃ w.c₁ := fun h =>
      hD.2.2.2.1 ((D.pointsLeft_iff_pointsRight w.c₁ w.c₃).mpr h)
    have hD31nl : ¬ D.pointsLeft w.c₃ w.c₁ := fun h =>
      hD.2.2.1 ((D.pointsRight_iff_pointsLeft w.c₁ w.c₃).mpr h)
    have hD32nr : ¬ D.pointsRight w.c₃ w.c₂ := fun h =>
      hD.2.2.2.2.2 ((D.pointsLeft_iff_pointsRight w.c₂ w.c₃).mpr h)
    have hD32nl : ¬ D.pointsLeft w.c₃ w.c₂ := fun h =>
      hD.2.2.2.2.1 ((D.pointsRight_iff_pointsLeft w.c₂ w.c₃).mpr h)
    have hD'21r : D'.pointsRight w.c₂ w.c₁ := (D'.pointsRight_iff_pointsLeft w.c₂ w.c₁).mpr hD'.2.1
    have hD'21nl : ¬ D'.pointsLeft w.c₂ w.c₁ := D'.not_pointsLeft_of_pointsRight hD'21r
    have hD'31r : D'.pointsRight w.c₃ w.c₁ :=
      (D'.pointsRight_iff_pointsLeft w.c₃ w.c₁).mpr hD'.2.2.2.1
    have hD'31nl : ¬ D'.pointsLeft w.c₃ w.c₁ := D'.not_pointsLeft_of_pointsRight hD'31r
    have hD'32r : D'.pointsRight w.c₃ w.c₂ :=
      (D'.pointsRight_iff_pointsLeft w.c₃ w.c₂).mpr hD'.2.2.2.2.2
    have hD'32nl : ¬ D'.pointsLeft w.c₃ w.c₂ := D'.not_pointsLeft_of_pointsRight hD'32r
    by_cases h1 : c = w.c₁
    · subst h1
      rw [w.sum_split, w.sum_split, w.sum_split, w.sum_split, (hrest w.c₁).1, (hrest w.c₁).2]
      simp only [D.not_pointsRight_self, D.not_pointsLeft_self, D'.not_pointsRight_self,
        D'.not_pointsLeft_self, hD.1, hD.2.1, hD.2.2.1, hD.2.2.2.1,
        hD'.1, hD'.2.1, hD'.2.2.1, hD'.2.2.2.1,
        hsign2, hsign3, ↓reduceIte,
        Units.val_one, Units.val_neg]
      ring
    · by_cases h2 : c = w.c₂
      · subst h2
        rw [w.sum_split, w.sum_split, w.sum_split, w.sum_split, (hrest w.c₂).1, (hrest w.c₂).2]
        simp only [D.not_pointsRight_self, D.not_pointsLeft_self, D'.not_pointsRight_self,
          D'.not_pointsLeft_self, hD21nr, hD21nl, hD.2.2.2.2.1, hD.2.2.2.2.2,
          hD'21r, hD'21nl, hD'.2.2.2.2.1, hD'.2.2.2.2.2,
          hsign1, hsign3, ↓reduceIte,
          Units.val_one]
        ring
      · by_cases h3 : c = w.c₃
        · subst h3
          rw [w.sum_split, w.sum_split, w.sum_split, w.sum_split, (hrest w.c₃).1, (hrest w.c₃).2]
          simp only [D.not_pointsRight_self, D.not_pointsLeft_self, D'.not_pointsRight_self,
            D'.not_pointsLeft_self, hD31nr, hD31nl, hD32nr, hD32nl,
            hD'31r, hD'31nl, hD'32r, hD'32nl,
            hsign1, hsign2, ↓reduceIte,
            Units.val_one, Units.val_neg]
          ring
        · congr 1 <;> refine Finset.sum_congr rfl fun e _ => ?_
          · simp only [w.pointsRight_other c e h1 h2 h3, w.sign_eq]
          · simp only [w.pointsLeft_other c e h1 h2 h3, w.sign_eq]

include w in
theorem intersectionIndex_eq (c : Fin n) :
    D'.intersectionIndex c = D.intersectionIndex c := by
  have hd := w.degree_eq c
  rw [D'.degree_eq_if_isLeadLeft, D.degree_eq_if_isLeadLeft, w.isLeadLeft_eq] at hd
  cases h : D.isLeadLeft c <;> simp [h] at hd <;> omega

include w in
/-- **Lemma 3.1(3)**: every crossing `c` preserves its coloring number `u(c)` under an `Ω₃a`
move. -/
theorem coloringNumber_eq (c : Fin n) :
    coloringNumber D' c = coloringNumber D c := by
  rw [coloringNumber_eq_degree_mul_sign, coloringNumber_eq_degree_mul_sign,
    w.degree_eq, w.sign_eq]

/-- Fundamental degree sum relation in `Ω₃a` (Section 4, proof of Theorem 4.1):
`d(c₂) = d(c₁) + d(c₃)`. -/
theorem degree_c₂_eq_add : D.degree w.c₂ = D.degree w.c₁ + D.degree w.c₃ := by
  have hp0 : w.p < 2 * n := Nat.lt_of_succ_lt w.hp
  have hq0 : w.q < 2 * n := Nat.lt_of_succ_lt w.hq
  have hr0 : w.r < 2 * n := Nat.lt_of_succ_lt w.hr
  have h1 := coloringNumber_eq_degree_mul_sign D w.c₁
  have h2 := coloringNumber_eq_degree_mul_sign D w.c₂
  have h3 := coloringNumber_eq_degree_mul_sign D w.c₃
  rw [w.sign_c₁, Units.val_one, mul_one] at h1
  rw [w.sign_c₂, Units.val_neg, Units.val_one, mul_neg, mul_one] at h2
  rw [w.sign_c₃, Units.val_one, mul_one] at h3
  have hu1 : coloringNumber D w.c₁ =
      canonicalChengColoring D (⟨w.r + 1, w.hr⟩ : Fin (2 * n)).castSucc -
      canonicalChengColoring D (⟨w.q, hq0⟩ : Fin (2 * n)).succ := by
    simp [coloringNumber_def, coloringNumberOf_def, w.sign_c₁, w.overVisit_c₁_D, w.underVisit_c₁_D]
  have hu2 : coloringNumber D w.c₂ =
      canonicalChengColoring D (⟨w.p + 1, w.hp⟩ : Fin (2 * n)).castSucc -
      canonicalChengColoring D (⟨w.r, hr0⟩ : Fin (2 * n)).succ := by
    have hne : D.sign w.c₂ ≠ 1 := by rw [w.sign_c₂]; decide
    simp [coloringNumber_def, coloringNumberOf_def, hne, w.overVisit_c₂_D, w.underVisit_c₂_D]
  have hu3 : coloringNumber D w.c₃ =
      canonicalChengColoring D (⟨w.q + 1, w.hq⟩ : Fin (2 * n)).castSucc -
      canonicalChengColoring D (⟨w.p, hp0⟩ : Fin (2 * n)).succ := by
    simp [coloringNumber_def, coloringNumberOf_def, w.sign_c₃, w.overVisit_c₃_D, w.underVisit_c₃_D]
  have hp_step : canonicalChengColoring D (⟨w.p, hp0⟩ : Fin (2 * n)).succ =
      canonicalChengColoring D (⟨w.p + 1, w.hp⟩ : Fin (2 * n)).castSucc :=
    congrArg (canonicalChengColoring D) (Fin.ext rfl)
  have hq_step : canonicalChengColoring D (⟨w.q, hq0⟩ : Fin (2 * n)).succ =
      canonicalChengColoring D (⟨w.q + 1, w.hq⟩ : Fin (2 * n)).castSucc :=
    congrArg (canonicalChengColoring D) (Fin.ext rfl)
  have hr_step : canonicalChengColoring D (⟨w.r, hr0⟩ : Fin (2 * n)).succ =
      canonicalChengColoring D (⟨w.r + 1, w.hr⟩ : Fin (2 * n)).castSucc :=
    congrArg (canonicalChengColoring D) (Fin.ext rfl)
  omega

end Omega3aWitness

end Papers.arxiv_2606_10362
