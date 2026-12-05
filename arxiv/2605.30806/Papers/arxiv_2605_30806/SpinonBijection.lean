module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sota Miyazawa, Taichiro Takagi, "Novel
   energy preserving bijections between affine crystals for $U_q(\widehat{\mathfrak{sl}}_2)$ and
   integer partitions", arXiv:2605.30806 (v1), https://arxiv.org/abs/2605.30806. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_30806.PathEncoding

/-!
# Spinon Representation and Energy-Preserving Spinon Bijection

Formalizes Section 7.3 ("Relation to the spinon representation", `arXiv:2605.30806v1`) for both
levels $a = 0$ and $a = 1$:
1. Spinon content (`spinonContent`), ordering (`spinonOrder`, `spinonContent_pairwise`), and
   spinon up/down counts on $\mathcal{P}_{\Lambda_a}$.
2. Spinon energy formulas \eqref{eq:2026apr28_1} and \eqref{eq:2026apr28_2}
   (`leftEnergy_eq_sum_spinons_zero`, `leftEnergy_eq_sum_spinons_one`, `leftEnergy_eq_sum_spinons`).
3. The energy-preserving bijection `spinonEquiv (a : Fin 2) : PWeightSet a ≃ YoungDiagram`
   (`card_spinonToPartition`, `witness_spinon_example`).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2605_30806

open YoungDiagram Finset TauCeti NormalCrystal
open scoped BigOperators

/-! ### 1. Spinon Content, Ordering, and Weight Relations -/

/-- Spinon weak linear order from left to right: momentum strictly decreases (`y.1 < x.1`), and
at equal momentum down spinons (`false`) precede up spinons (`true`). -/
def spinonOrder (x y : ℕ × Bool) : Prop := y.1 < x.1 ∨ (x.1 = y.1 ∧ (!x.2 || y.2))

theorem spinonOrder_def (x y : ℕ × Bool) :
    spinonOrder x y ↔ y.1 < x.1 ∨ (x.1 = y.1 ∧ (!x.2 || y.2)) := Iff.rfl
/-- Decidable boolean comparator implementing `spinonOrder`. -/
def spinonOrderB (x y : ℕ × Bool) : Bool :=
  decide (y.1 < x.1) || (decide (x.1 = y.1) && (!x.2 || y.2))
theorem spinonOrderB_def (x y : ℕ × Bool) :
    spinonOrderB x y = (decide (y.1 < x.1) || (decide (x.1 = y.1) && (!x.2 || y.2))) := (rfl)
@[simp] theorem spinonOrderB_eq_true_iff (x y : ℕ × Bool) :
    spinonOrderB x y = true ↔ spinonOrder x y := by simp [spinonOrderB_def, spinonOrder_def]
theorem spinonOrder_refl (x : ℕ × Bool) : spinonOrder x x := Or.inr ⟨rfl, by cases x.2 <;> rfl⟩
theorem spinonOrder_trans {x y z : ℕ × Bool}
    (h₁ : spinonOrder x y) (h₂ : spinonOrder y z) : spinonOrder x z := by
  rcases h₁ with _ | ⟨_, _⟩ <;> rcases h₂ with _ | ⟨_, _⟩ <;> try exact Or.inl (by omega)
  exact Or.inr ⟨by omega, by cases hx : x.2 <;> cases hy : y.2 <;> cases hz : z.2 <;> simp_all⟩
theorem spinonOrder_antisymm {x y : ℕ × Bool}
    (h₁ : spinonOrder x y) (h₂ : spinonOrder y x) : x = y := by
  rcases h₁ with _ | ⟨hxy, _⟩ <;> rcases h₂ with _ | ⟨_, _⟩ <;> try omega
  exact Prod.ext hxy (by cases hx : x.2 <;> cases hy : y.2 <;> simp_all)
theorem spinonOrder_total (x y : ℕ × Bool) : spinonOrder x y ∨ spinonOrder y x := by
  rcases lt_trichotomy x.1 y.1 with hlt | heq | hgt
  · exact Or.inr (Or.inl hlt)
  · cases hx : x.2 <;> cases hy : y.2 <;> simp [spinonOrder_def, heq, hx, hy]
  · exact Or.inl (Or.inl hgt)
theorem spinonOrder_fst_le {x y : ℕ × Bool} (h : spinonOrder x y) : y.1 ≤ x.1 := by
  rcases h with _ | ⟨_, _⟩ <;> omega

private lemma pairwise_cons_of_chain {α : Type*} (R : α → α → Prop)
    (ht : ∀ {x y z}, R x y → R y z → R x z) {x : α} :
    ∀ {l : List α}, l.Pairwise R → (∀ h, l.head? = some h → R x h) → (x :: l).Pairwise R
  | [], _, _ => List.pairwise_singleton R x
  | h :: _, hpw, hx => by
    rw [List.pairwise_cons] at hpw ⊢
    exact ⟨fun y hy ↦ (List.mem_cons.mp hy).elim (fun e ↦ e ▸ hx h rfl)
      (fun hyt ↦ ht (hx h rfl) (hpw.1 y hyt)), List.pairwise_cons.mpr hpw⟩
private lemma bitAt_eq_getElem_of_sub_eq {a : Fin 2} {w : List Bool} {j idx : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j ≤ w.length) (heq : w.length - j = idx) :
    bitAt a w j = w[idx]'(by omega) := by rw [bitAt_of_mem a w hj1 hj2]; subst heq; rfl

/-- Spinon pairs `(momentum, sign)` emitted by a descending list of strings `(u_i, v_i)`
(`true` = up `↑ / +`, `false` = down `↓ / -`). -/
def stringSpinons (a : Fin 2) (w : List Bool) : List (ℕ × ℕ) → List (ℕ × Bool)
  | [] => []
  | (u, v) :: rest => (u - (rest.length + 1), !(bitAt a w (2 * u))) ::
      (v - (rest.length + 1), !(bitAt a w (2 * v - 1))) :: stringSpinons a w rest
@[simp] theorem stringSpinons_nil (a : Fin 2) (w : List Bool) : stringSpinons a w [] = [] := (rfl)
@[simp] theorem stringSpinons_cons (a : Fin 2) (w : List Bool) (u v : ℕ) (rest : List (ℕ × ℕ)) :
    stringSpinons a w ((u, v) :: rest) = (u - (rest.length + 1), !(bitAt a w (2 * u))) ::
      (v - (rest.length + 1), !(bitAt a w (2 * v - 1))) :: stringSpinons a w rest := (rfl)
@[simp] theorem stringSpinons_length (a : Fin 2) (w : List Bool) (l : List (ℕ × ℕ)) :
    (stringSpinons a w l).length = 2 * l.length := by
  induction l with | nil => simp | cons p _ ih => rcases p with ⟨_, _⟩; simp [ih]; omega

/-- Ordered list of spinons `(momentum, sign)` in a finite word `w` at level `a : Fin 2`, from
left to right (`2N + a` spinons total, `true` = up, `false` = down). -/
def spinonContent (a : Fin 2) (w : List Bool) : List (ℕ × Bool) :=
  let s := stringSpinons a w (stringsOfWord a w)
  if a = 0 then s
  else (w.length / 2 - (stringsOfWord a w).length, !(bitAt 1 w (2 * (w.length / 2) + 1))) :: s
theorem spinonContent_def (a : Fin 2) (w : List Bool) :
    spinonContent a w = let s := stringSpinons a w (stringsOfWord a w)
      if a = 0 then s else
        (w.length / 2 - (stringsOfWord a w).length, !(bitAt 1 w (2 * (w.length / 2) + 1))) :: s :=
  (rfl)
@[simp] theorem spinonContent_zero (w : List Bool) :
    spinonContent 0 w = stringSpinons 0 w (stringsOfWord 0 w) := (rfl)
@[simp] theorem spinonContent_one (w : List Bool) :
    spinonContent 1 w =
      (w.length / 2 - (stringsOfWord 1 w).length, !(bitAt 1 w (2 * (w.length / 2) + 1))) ::
        stringSpinons 1 w (stringsOfWord 1 w) := (rfl)
@[simp] theorem spinonContent_length (a : Fin 2) (w : List Bool) :
    (spinonContent a w).length = 2 * (stringsOfWord a w).length + a.val := by fin_cases a <;> simp

private lemma length_le_snd_of_strings_pairwise :
    ∀ {l : List (ℕ × ℕ)}, l.Pairwise (fun uv₁ uv₂ ↦ uv₂.1 < uv₁.2) →
      (∀ uv ∈ l, 1 ≤ uv.2 ∧ uv.2 ≤ uv.1) → ∀ u v rest, l = (u, v) :: rest → rest.length + 1 ≤ v
  | [], _, _, _, _, _, h => by simp at h
  | (u₀, v₀) :: rest₀, hpw, hb, _, _, _, h => by
    obtain ⟨h1, rfl⟩ := List.cons.inj h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
    cases rest₀ with | nil => exact (hb (u₀, v₀) List.mem_cons_self).1 | cons p rest₁ =>
      rcases p with ⟨u', v'⟩; rw [List.pairwise_cons] at hpw
      have := length_le_snd_of_strings_pairwise hpw.2
        (fun x hx ↦ hb x (List.mem_cons_of_mem _ hx)) u' v' rest₁ rfl
      have := hpw.1 (u', v') List.mem_cons_self
      have := (hb (u', v') (List.mem_cons_of_mem _ List.mem_cons_self)).2
      simp only [List.length_cons]; omega
private lemma length_le_of_strings_pairwise {l : List (ℕ × ℕ)} {m : ℕ}
    (hpw : l.Pairwise (fun uv₁ uv₂ ↦ uv₂.1 < uv₁.2))
    (hb : ∀ uv ∈ l, 1 ≤ uv.2 ∧ uv.2 ≤ uv.1 ∧ uv.1 ≤ m) : l.length ≤ m := by
  cases l with | nil => simp | cons p rest =>
    rcases p with ⟨u, v⟩
    have := length_le_snd_of_strings_pairwise hpw
      (fun x hx ↦ ⟨(hb x hx).1, (hb x hx).2.1⟩) u v rest rfl
    have := (hb (u, v) List.mem_cons_self).2; simp only [List.length_cons]; omega

private lemma stringSpinons_pairwise_aux (a : Fin 2) (w : List Bool) :
    ∀ {l : List (ℕ × ℕ)}, l.Pairwise (fun uv₁ uv₂ ↦ uv₂.1 < uv₁.2) →
      (∀ uv ∈ l, IsString a w uv.1 uv.2) → (stringSpinons a w l).Pairwise spinonOrder
  | [], _, _ => .nil
  | (u, v) :: rest, hpw, hstr => by
    have hpw_c := List.pairwise_cons.mp hpw; have hs_uv := hstr (u, v) List.mem_cons_self
    have hbounds : ∀ uv ∈ (u, v) :: rest, 1 ≤ uv.2 ∧ uv.2 ≤ uv.1 := fun uv huv ↦
      let hs := (isString_def a w uv.1 uv.2).mp (hstr uv huv); ⟨hs.1, hs.2.1⟩
    have hiv := length_le_snd_of_strings_pairwise hpw hbounds u v rest rfl
    have hvu := (hbounds (u, v) List.mem_cons_self).2
    have ih := stringSpinons_pairwise_aux a w hpw_c.2 fun x hx ↦ hstr x (List.mem_cons_of_mem _ hx)
    have h_step2 : (v - (rest.length + 1), !(bitAt a w (2 * v - 1))) ::
        stringSpinons a w rest |>.Pairwise spinonOrder := by
      refine pairwise_cons_of_chain spinonOrder spinonOrder_trans ih fun h hd ↦ ?_
      cases rest with | nil => simp at hd | cons p' rest' =>
        rcases p' with ⟨u', v'⟩
        simp only [stringSpinons_cons, List.head?_cons, Option.some.injEq] at hd; subst hd
        have hs_next := hstr (u', v') (List.mem_cons_of_mem _ List.mem_cons_self)
        have hi' : rest'.length + 1 ≤ u' := (length_le_snd_of_strings_pairwise hpw_c.2
          (fun uv huv ↦ hbounds uv (List.mem_cons_of_mem _ huv)) u' v' rest' rfl).trans
          (hbounds (u', v') (List.mem_cons_of_mem _ List.mem_cons_self)).2
        have hu'v := hpw_c.1 (u', v') List.mem_cons_self
        simp only [List.length_cons, spinonOrder_def]
        by_cases hlt : u' + 1 < v; · exact Or.inl (by omega)
        · refine Or.inr ⟨by omega, ?_⟩
          rcases (isString_iff_boundaries.mp hs_next).2.2.2.2.2.2 with h | h | h
          · exact absurd h (by have := (isString_def a w u v).mp hs_uv; omega)
          · exact absurd h ((by omega : v = u' + 1) ▸
              ((isString_def a w u v).mp hs_uv).2.2.2.1 v le_rfl hvu)
          · have hsp := (isBlockSpot01_def a w (u' + 1)).mp h
            rw [show 2 * (u' + 1) - 1 = 2 * v - 1 by omega,
              show 2 * (u' + 1) - 2 = 2 * u' by omega] at hsp
            rcases hsp.2.2 with h1 | h1 <;> simp [h1]
    refine pairwise_cons_of_chain spinonOrder spinonOrder_trans h_step2 fun h hd ↦ ?_
    simp only [List.head?_cons, Option.some.injEq] at hd; subst hd; rw [spinonOrder_def]
    by_cases hlt : v < u; · exact Or.inl (by omega)
    · have : u = v := by omega
      subst this; refine Or.inr ⟨rfl, ?_⟩
      have hblk := ((isString_def a w u u).mp hs_uv).2.2.2.1 u le_rfl le_rfl
      rw [blockAt_def] at hblk
      cases h1 : bitAt a w (2 * u) <;> cases h2 : bitAt a w (2 * u - 1) <;> simp_all

theorem spinonContent_pairwise {a : Fin 2} {w : List Bool} (hc : IsCanonWord a w) :
    (spinonContent a w).Pairwise spinonOrder := by
  have hstr := stringSpinons_pairwise_aux a w (stringsOfWord_pairwise a w)
    fun _ huv ↦ mem_stringsOfWord_iff.mp huv
  obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> [left; right] <;> rfl
  · rw [spinonContent_zero]; exact hstr
  · rw [spinonContent_one]
    refine pairwise_cons_of_chain spinonOrder spinonOrder_trans hstr fun h hd ↦ ?_
    cases hst : stringsOfWord 1 w with | nil => simp [hst] at hd | cons p rest =>
      rcases p with ⟨u, v⟩; rw [hst, stringSpinons_cons, List.head?_cons, Option.some.injEq] at hd
      subst hd; have hpw := stringsOfWord_pairwise 1 w; have hb := stringsOfWord_bounds 1 w
      rw [hst] at hpw hb; have hu_le := (hb (u, v) List.mem_cons_self).2.2
      have hiv : rest.length + 1 ≤ u := (length_le_snd_of_strings_pairwise hpw
        (fun x hx ↦ ⟨(hb x hx).1, (hb x hx).2.1⟩) u v rest rfl).trans
        (hb (u, v) List.mem_cons_self).2.1
      rw [spinonOrder_def]; simp only [List.length_cons]
      by_cases hlt : u < w.length / 2; · exact Or.inl (by omega)
      · refine Or.inr ⟨by omega, ?_⟩; obtain ⟨hmod, hno⟩ := (isCanonWord_iff 1 w).mp hc
        have hmpos : 1 ≤ w.length / 2 := by have := (hb (u, v) List.mem_cons_self).1; omega
        rcases w with _ | ⟨x, _ | ⟨y, t⟩⟩ <;> try (simp at hmpos; done)
        have h2m : 2 * ((x :: y :: t).length / 2) + 1 = (x :: y :: t).length := by
          simp at hmod ⊢; omega
        have hxy : (x, y) ≠ (false, true) := fun h ↦ by
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact hno ⟨t, rfl⟩
        have hb1 := bitAt_eq_getElem_of_sub_eq (a := 1) (w := x :: y :: t)
          (j := 2 * ((x :: y :: t).length / 2) + 1) (idx := 0) (by omega) (by omega) (by omega)
        have hb2 := bitAt_eq_getElem_of_sub_eq (a := 1) (w := x :: y :: t)
          (j := 2 * u) (idx := 1) (by omega) (by omega) (by omega)
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hb1 hb2
        rw [hb1, hb2]; cases x <;> cases y <;> simp_all

private lemma countP_true_sub_false (l : List (ℕ × Bool)) :
    (l.countP (·.2 = true) : ℤ) - (l.countP (·.2 = false) : ℤ) =
      (l.map fun x ↦ if x.2 then (1 : ℤ) else -1).sum := by
  induction l with | nil => simp | cons x _ ih =>
    cases hx : x.2 <;> rw [List.countP_cons, List.countP_cons, List.map_cons, List.sum_cons, hx] <;>
      [change ((_ + 0 : ℕ) : ℤ) - ((_ + 1 : ℕ) : ℤ) = -1 + _;
       change ((_ + 1 : ℕ) : ℤ) - ((_ + 0 : ℕ) : ℤ) = 1 + _] <;> omega
private lemma countP_true_add_false (l : List (ℕ × Bool)) :
    l.countP (·.2 = true) + l.countP (·.2 = false) = l.length := by
  induction l with | nil => simp | cons x _ ih =>
    cases hx : x.2 <;> rw [List.countP_cons, List.countP_cons, List.length_cons, hx] <;>
      [change (_ + 0) + (_ + 1) = _ + 1; change (_ + 1) + (_ + 0) = _ + 1] <;> omega
private lemma sum_sgn_stringSpinons (a : Fin 2) (w : List Bool) (l : List (ℕ × ℕ)) :
    ((stringSpinons a w l).map fun x ↦ if x.2 then (1 : ℤ) else -1).sum =
      (l.map fun uv ↦ (if bitAt a w (2 * uv.1) then (-1 : ℤ) else 1) +
        (if bitAt a w (2 * uv.2 - 1) then (-1 : ℤ) else 1)).sum := by
  induction l with | nil => simp | cons uv _ ih =>
    rcases uv with ⟨u, v⟩; simp only [stringSpinons_cons, List.map_cons, List.sum_cons, ih]
    cases bitAt a w (2 * u) <;> cases bitAt a w (2 * v - 1) <;> simp <;> omega

theorem spinonContent_countP_diff {a : Fin 2} {w : List Bool} (hw : w.length % 2 = a.val) :
    ((spinonContent a w).countP (·.2 = true) : ℤ) -
        ((spinonContent a w).countP (·.2 = false) : ℤ) =
      (w.count false : ℤ) - w.count true := by
  rw [countP_true_sub_false]
  have hcnt := count_false_sub_count_true_eq_spinons (by omega : w.length =
    2 * (w.length / 2) + a.val)
  obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> [left; right] <;> rfl
  · rw [spinonContent_zero, sum_sgn_stringSpinons]; simpa using hcnt.symm
  · rw [ite_eq_left (rfl : (1 : Fin 2) = 1)] at hcnt
    rw [spinonContent_one, List.map_cons, List.sum_cons, sum_sgn_stringSpinons]; dsimp only
    cases hbit : bitAt 1 w (2 * (w.length / 2) + 1) <;> simp_all
theorem spinonContent_countP_true {a : Fin 2} {p : KyotoPath a} (hp : p ∈ PWeightSet a) :
    (spinonContent a (toWord p)).countP (·.2 = true) =
      (stringsOfWord a (toWord p)).length + a.val := by
  have := spinonContent_countP_diff (toWord_length_mod_two p)
  have hsum := countP_true_add_false (spinonContent a (toWord p)); rw [spinonContent_length] at hsum
  rw [mem_PWeightSet_iff, kyotoCrystal_φ, kyotoCrystal_ε] at hp
  have := wordPhi1_sub_wordEps1 (toWord p); omega
theorem spinonContent_countP_false {a : Fin 2} {p : KyotoPath a} (hp : p ∈ PWeightSet a) :
    (spinonContent a (toWord p)).countP (·.2 = false) = (stringsOfWord a (toWord p)).length := by
  have := spinonContent_countP_true hp
  have hsum := countP_true_add_false (spinonContent a (toWord p)); rw [spinonContent_length] at hsum
  omega

/-! ### 2. Spinon Energy Formulas \eqref{eq:2026apr28_1} and \eqref{eq:2026apr28_2} -/

private lemma sum_fst_stringSpinons_add_sq (a : Fin 2) (w : List Bool) :
    ∀ {l : List (ℕ × ℕ)}, l.Pairwise (fun uv₁ uv₂ ↦ uv₂.1 < uv₁.2) →
      (∀ uv ∈ l, 1 ≤ uv.2 ∧ uv.2 ≤ uv.1) →
      (((stringSpinons a w l).map Prod.fst).sum : ℤ) + (l.length : ℤ) ^ 2 =
        (l.map fun uv ↦ (uv.1 : ℤ) + uv.2 - 1).sum
  | [], _, _ => by simp
  | (u, v) :: rest, hpw, hb => by
    have ih := sum_fst_stringSpinons_add_sq a w (List.pairwise_cons.mp hpw).2
      fun uv huv ↦ hb uv (List.mem_cons_of_mem _ huv)
    have := length_le_snd_of_strings_pairwise hpw hb u v rest rfl
    have := (hb (u, v) List.mem_cons_self).2
    simp only [stringSpinons_cons, List.map_cons, List.sum_cons, List.length_cons]
    push_cast at ih ⊢
    rw [show ((u - (rest.length + 1) : ℕ) : ℤ) = (u : ℤ) - (rest.length + 1) by omega,
      show ((v - (rest.length + 1) : ℕ) : ℤ) = (v : ℤ) - (rest.length + 1) by omega]
    linear_combination ih
theorem leftEnergy_eq_sum_spinons_zero {p : KyotoPath 0} :
    leftEnergy p = ((spinonContent 0 (toWord p)).map Prod.fst).sum +
      (stringsOfWord 0 (toWord p)).length ^ 2 := by
  zify; rw [coe_leftEnergy, leftEnergyInt_def,
    leftEnergyWord_zero_eq_sum_strings (toWord_length_mod_two p), spinonContent_zero,
    ← sum_fst_stringSpinons_add_sq 0 (toWord p) (stringsOfWord_pairwise 0 (toWord p))
      fun uv huv ↦ ⟨(stringsOfWord_bounds 0 (toWord p) uv huv).1,
        (stringsOfWord_bounds 0 (toWord p) uv huv).2.1⟩]; push_cast; rfl
theorem leftEnergy_eq_sum_spinons_one {p : KyotoPath 1} :
    leftEnergy p = ((spinonContent 1 (toWord p)).map Prod.fst).sum +
      (stringsOfWord 1 (toWord p)).length * ((stringsOfWord 1 (toWord p)).length + 1) := by
  have h1 := leftEnergyWord_one_eq_sum_strings (toWord_isCanonWord p)
  have h2 := sum_fst_stringSpinons_add_sq 1 (toWord p) (stringsOfWord_pairwise 1 (toWord p))
    fun uv huv ↦ ⟨(stringsOfWord_bounds 1 (toWord p) uv huv).1,
      (stringsOfWord_bounds 1 (toWord p) uv huv).2.1⟩
  have hlen := length_le_of_strings_pairwise (stringsOfWord_pairwise 1 (toWord p))
    (stringsOfWord_bounds 1 (toWord p))
  zify; rw [coe_leftEnergy, leftEnergyInt_def, h1, ← h2]
  simp only [spinonContent_one, List.map_cons, List.sum_cons]; push_cast
  rw [show ((toWord p).length : ℤ) / 2 = ↑((toWord p).length / 2) by omega,
    show (((toWord p).length / 2 - (stringsOfWord 1 (toWord p)).length : ℕ) : ℤ) =
      ((toWord p).length / 2 : ℕ) - (stringsOfWord 1 (toWord p)).length by omega]; ring
theorem leftEnergy_eq_sum_spinons {a : Fin 2} (p : KyotoPath a) :
    leftEnergy p = ((spinonContent a (toWord p)).map Prod.fst).sum +
      (stringsOfWord a (toWord p)).length * ((stringsOfWord a (toWord p)).length + a.val) := by
  obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> [left; right] <;> rfl
  · simpa [sq] using leftEnergy_eq_sum_spinons_zero (p := p)
  · exact leftEnergy_eq_sum_spinons_one (p := p)

/-! ### 3. Forward Map `spinonToPartition` and Energy Preservation -/

/-- Weakly decreasing list of momenta of up spinons (`↑ / +`) in `spinonContent a w`. -/
def spinonPlusMomenta (a : Fin 2) (w : List Bool) : List ℕ :=
  ((spinonContent a w).filter (·.2)).map Prod.fst
/-- Weakly decreasing list of momenta of down spinons (`↓ / -`) in `spinonContent a w`. -/
def spinonMinusMomenta (a : Fin 2) (w : List Bool) : List ℕ :=
  ((spinonContent a w).filter (!·.2)).map Prod.fst
theorem spinonPlusMomenta_def (a : Fin 2) (w : List Bool) :
    spinonPlusMomenta a w = ((spinonContent a w).filter (·.2)).map Prod.fst := (rfl)
theorem spinonMinusMomenta_def (a : Fin 2) (w : List Bool) :
    spinonMinusMomenta a w = ((spinonContent a w).filter (!·.2)).map Prod.fst := (rfl)
private lemma pairwise_fst_ge_of_spinonOrder {l : List (ℕ × Bool)}
    (hl : l.Pairwise spinonOrder) : (l.map Prod.fst).Pairwise (· ≥ ·) := by
  induction l with | nil => simp | cons _ _ ih =>
    rw [List.pairwise_cons] at hl; rw [List.map_cons, List.pairwise_cons]
    exact ⟨fun k hk ↦ let ⟨_, hy, e⟩ := List.mem_map.mp hk; e ▸ spinonOrder_fst_le (hl.1 _ hy),
      ih hl.2⟩
theorem spinonPlusMomenta_sortedGE {a : Fin 2} {w : List Bool} (hc : IsCanonWord a w) :
    (spinonPlusMomenta a w).SortedGE :=
  (pairwise_fst_ge_of_spinonOrder ((spinonContent_pairwise hc).filter _)).sortedGE
theorem spinonMinusMomenta_sortedGE {a : Fin 2} {w : List Bool} (hc : IsCanonWord a w) :
    (spinonMinusMomenta a w).SortedGE :=
  (pairwise_fst_ge_of_spinonOrder ((spinonContent_pairwise hc).filter _)).sortedGE
theorem spinonPlusMomenta_length {a : Fin 2} {p : KyotoPath a} (hp : p ∈ PWeightSet a) :
    (spinonPlusMomenta a (toWord p)).length = (stringsOfWord a (toWord p)).length + a.val := by
  rw [spinonPlusMomenta_def, List.length_map, ← List.countP_eq_length_filter]
  simpa [decide_eq_true_eq] using spinonContent_countP_true hp
theorem spinonMinusMomenta_length {a : Fin 2} {p : KyotoPath a} (hp : p ∈ PWeightSet a) :
    (spinonMinusMomenta a (toWord p)).length = (stringsOfWord a (toWord p)).length := by
  rw [spinonMinusMomenta_def, List.length_map, ← List.countP_eq_length_filter]
  simpa [Bool.not_eq_true', decide_eq_true_eq] using spinonContent_countP_false hp
private lemma sum_filter_add_filter_not (l : List (ℕ × Bool)) :
    ((l.filter (·.2)).map Prod.fst).sum + ((l.filter (!·.2)).map Prod.fst).sum =
      (l.map Prod.fst).sum := by
  induction l with | nil => simp | cons x _ _ => cases hx : x.2 <;> simp [hx] <;> omega
private lemma colLen_zero_ofRowLens_le {l : List ℕ} (hl : l.SortedGE) :
    (ofRowLens l hl).colLen 0 ≤ l.length := by
  by_contra! hlt; exact lt_irrefl _ (mem_ofRowLens.mp (mem_iff_lt_colLen.mpr hlt)).1
private lemma card_ofRowLens {l : List ℕ} (hl : l.SortedGE) : (ofRowLens l hl).card = l.sum := by
  rw [card_eq_sum_range_rowLen _ (colLen_zero_ofRowLens_le hl),
    ← Fin.sum_univ_eq_sum_range (n := l.length),
    Finset.sum_congr rfl (fun (i : Fin l.length) _ ↦ rowLen_ofRowLens i)]
  simp only [Fin.getElem_fin, Fin.sum_univ_getElem]
/-- Young diagram $\lambda^+ = (\lambda^+_1, \dots, \lambda^+_{N+a})$ of up-spinon momenta. -/
noncomputable def spinonPlusDiag {a : Fin 2} (p : PWeightSet a) : YoungDiagram :=
  ofRowLens (spinonPlusMomenta a (toWord p.1)) (spinonPlusMomenta_sortedGE (toWord_isCanonWord p.1))
/-- Young diagram $\lambda^- = (\lambda^-_1, \dots, \lambda^-_N)$ of down-spinon momenta. -/
noncomputable def spinonMinusDiag {a : Fin 2} (p : PWeightSet a) : YoungDiagram :=
  ofRowLens (spinonMinusMomenta a (toWord p.1))
    (spinonMinusMomenta_sortedGE (toWord_isCanonWord p.1))
theorem spinonPlusDiag_def {a : Fin 2} (p : PWeightSet a) :
    spinonPlusDiag p = ofRowLens (spinonPlusMomenta a (toWord p.1))
      (spinonPlusMomenta_sortedGE (toWord_isCanonWord p.1)) := (rfl)
theorem spinonMinusDiag_def {a : Fin 2} (p : PWeightSet a) :
    spinonMinusDiag p = ofRowLens (spinonMinusMomenta a (toWord p.1))
      (spinonMinusMomenta_sortedGE (toWord_isCanonWord p.1)) := (rfl)
theorem spinonPlusDiag_colLen_le {a : Fin 2} (p : PWeightSet a) :
    (spinonPlusDiag p).colLen 0 ≤ (stringsOfWord a (toWord p.1)).length + a.val :=
  (colLen_zero_ofRowLens_le _).trans_eq (spinonPlusMomenta_length p.2)
theorem spinonMinusDiag_colLen_le {a : Fin 2} (p : PWeightSet a) :
    (spinonMinusDiag p).colLen 0 ≤ (stringsOfWord a (toWord p.1)).length :=
  (colLen_zero_ofRowLens_le _).trans_eq (spinonMinusMomenta_length p.2)
/-- Forward map from `PWeightSet a` to `YoungDiagram` assembling the $N \times (N + a)$ Durfee
rectangle, wing $A_a = \lambda^-$, and leg $L_a = (\lambda^+)'$. -/
noncomputable def spinonToPartition {a : Fin 2} (p : PWeightSet a) : YoungDiagram :=
  ofDurfeeRectDecomp a (stringsOfWord a (toWord p.1)).length
    (spinonMinusDiag p) (spinonPlusDiag p).transpose
    (spinonMinusDiag_colLen_le p) (by rw [rowLen_transpose]; exact spinonPlusDiag_colLen_le p)
theorem spinonToPartition_def {a : Fin 2} (p : PWeightSet a) :
    spinonToPartition p = ofDurfeeRectDecomp a (stringsOfWord a (toWord p.1)).length
      (spinonMinusDiag p) (spinonPlusDiag p).transpose (spinonMinusDiag_colLen_le p)
      (by rw [rowLen_transpose]; exact spinonPlusDiag_colLen_le p) := (rfl)
theorem card_spinonToPartition {a : Fin 2} (p : PWeightSet a) :
    (spinonToPartition p).card = leftEnergy p.1 := by
  rw [spinonToPartition_def, card_ofDurfeeRectDecomp, card_transpose,
    spinonMinusDiag_def, spinonPlusDiag_def, card_ofRowLens, card_ofRowLens,
    spinonMinusMomenta_def, spinonPlusMomenta_def, add_assoc, add_comm ((_ : List ℕ).sum),
    sum_filter_add_filter_not, leftEnergy_eq_sum_spinons, add_comm]

/-! ### 4. Inverse Map `partitionToSpinon` and Spinon Bijection `spinonEquiv` -/

/-- Sorted spinon content extracted from `π` via its `N × (N + a)` Durfee decomposition. -/
def spinonSortedList (a : Fin 2) (π : YoungDiagram) : List (ℕ × Bool) :=
  let N := durfeeRect a π
  ((List.ofFn fun j : Fin (N + a.val) ↦ ((legDiag a π).transpose.rowLen j.1, true)) ++
    (List.ofFn fun j : Fin N ↦ ((wing a π).rowLen j.1, false))).mergeSort spinonOrderB
theorem spinonSortedList_def (a : Fin 2) (π : YoungDiagram) :
    spinonSortedList a π = ((List.ofFn fun j : Fin (durfeeRect a π + a.val) ↦
        ((legDiag a π).transpose.rowLen j.1, true)) ++
      (List.ofFn fun j : Fin (durfeeRect a π) ↦ ((wing a π).rowLen j.1, false))).mergeSort
      spinonOrderB := (rfl)
private lemma spinonSortedList_perm (a : Fin 2) (π : YoungDiagram) :
    (spinonSortedList a π).Perm ((List.ofFn fun j : Fin (durfeeRect a π + a.val) ↦
        ((legDiag a π).transpose.rowLen j.1, true)) ++
      (List.ofFn fun j : Fin (durfeeRect a π) ↦ ((wing a π).rowLen j.1, false))) :=
  List.mergeSort_perm _ _
private lemma spinonSortedList_pairwise (a : Fin 2) (π : YoungDiagram) :
    (spinonSortedList a π).Pairwise spinonOrder := by
  rw [spinonSortedList_def]
  refine (List.pairwise_mergeSort
    (fun x y z h1 h2 ↦ (spinonOrderB_eq_true_iff x z).mpr (spinonOrder_trans
      ((spinonOrderB_eq_true_iff x y).mp h1) ((spinonOrderB_eq_true_iff y z).mp h2)))
    (fun x y ↦ by
      rw [Bool.or_eq_true, spinonOrderB_eq_true_iff, spinonOrderB_eq_true_iff]
      exact spinonOrder_total x y) _).imp fun h ↦ (spinonOrderB_eq_true_iff _ _).mp h
private lemma spinonSortedList_length (a : Fin 2) (π : YoungDiagram) :
    (spinonSortedList a π).length = 2 * durfeeRect a π + a.val := by
  rw [(spinonSortedList_perm a π).length_eq, List.length_append, List.length_ofFn, List.length_ofFn]
  omega
private lemma spinonSortedList_countP_true (a : Fin 2) (π : YoungDiagram) :
    (spinonSortedList a π).countP (·.2 = true) = durfeeRect a π + a.val := by
  rw [(spinonSortedList_perm a π).countP_eq _, List.countP_append,
    List.countP_eq_length_filter, List.filter_eq_self.mpr (fun _ hx ↦ by
      obtain ⟨_, rfl⟩ := List.mem_ofFn.mp hx; rfl), List.length_ofFn,
    List.countP_eq_zero.mpr (fun _ hx ↦ by obtain ⟨_, rfl⟩ := List.mem_ofFn.mp hx; simp), add_zero]
private lemma spinonSortedList_countP_false (a : Fin 2) (π : YoungDiagram) :
    (spinonSortedList a π).countP (·.2 = false) = durfeeRect a π := by
  have := countP_true_add_false (spinonSortedList a π)
  rw [spinonSortedList_length, spinonSortedList_countP_true] at this; omega

private abbrev StringSpec := (ℕ × ℕ) × (Bool × Bool)
private def spinonsToStringSpecs : List (ℕ × Bool) → List StringSpec
  | (kL, sL) :: (kR, sR) :: rest =>
    ((kL + (rest.length / 2 + 1), kR + (rest.length / 2 + 1)), (sL, sR)) ::
      spinonsToStringSpecs rest
  | _ => []
private def specBlockAt : List StringSpec → ℕ → Bool × Bool
  | [], _ => (false, true)
  | ((u, v), (sL, sR)) :: rest, r =>
    if r = u then (!sL, if u = v then !sR else false) else if r = v then (true, !sR)
    else if v < r ∧ r < u then (true, false) else specBlockAt rest r
private def wordFromBlocks : ℕ → (ℕ → Bool × Bool) → List Bool
  | 0, _ => [] | k + 1, blk => (blk (k + 1)).1 :: (blk (k + 1)).2 :: wordFromBlocks k blk
private lemma wordFromBlocks_length (m : ℕ) (blk : ℕ → Bool × Bool) :
    (wordFromBlocks m blk).length = 2 * m := by
  induction m with | zero => rfl | succ _ ih => simp [wordFromBlocks, ih]; omega
private lemma head_two_wordFromBlocks {m : ℕ} (hm : 1 ≤ m) (blk : ℕ → Bool × Bool) :
    wordFromBlocks m blk = (blk m).1 :: (blk m).2 :: wordFromBlocks (m - 1) blk := by
  obtain ⟨_, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0); rfl
private def spinonsToWord (a : Fin 2) (s : List (ℕ × Bool)) : List Bool :=
  if a = 0 then let specs := spinonsToStringSpecs s
    wordFromBlocks (match specs with | [] => 0 | sp :: _ => sp.1.1) (specBlockAt specs)
  else match s with
    | [] => [false]
    | (kTop, sTop) :: tail =>
      let specs := spinonsToStringSpecs tail
      (!sTop) :: wordFromBlocks (kTop + specs.length) (specBlockAt specs)
private lemma bitAt_cons_of_le (a₀ a : Fin 2) (x : Bool) (u : List Bool) {j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j ≤ u.length) : bitAt a (x :: u) j = bitAt a₀ u j := by
  rw [bitAt_of_mem a (x :: u) hj1 (by simp; omega), bitAt_of_mem a₀ u hj1 hj2]
  simp only [List.length_cons, show u.length + 1 - j = (u.length - j) + 1 by omega,
    List.getElem_cons_succ]
private lemma bitAt_cons_cons_of_le (a : Fin 2) (x y : Bool) (u : List Bool) {j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j ≤ u.length) : bitAt a (x :: y :: u) j = bitAt 0 u j :=
  (bitAt_cons_of_le 0 a x (y :: u) hj1 (by simp; omega)).trans (bitAt_cons_of_le 0 0 y u hj1 hj2)
private lemma blockAt_wordFromBlocks {m k : ℕ} (blk : ℕ → Bool × Bool)
    (hk1 : 1 ≤ k) (hk2 : k ≤ m) : blockAt 0 (wordFromBlocks m blk) k = blk k := by
  induction m with | zero => omega | succ m ih =>
    dsimp only [wordFromBlocks]; have hlen := wordFromBlocks_length m blk
    by_cases hkm : k = m + 1
    · subst hkm; rw [blockAt_def, bitAt_of_mem 0 _ (by omega) (by simp [hlen]; omega),
        bitAt_of_mem 0 _ (by omega) (by simp [hlen]; omega)]
      simp only [List.length_cons, hlen, show 2 * m + 1 + 1 - 2 * (m + 1) = 0 by omega,
        show 2 * m + 1 + 1 - (2 * (m + 1) - 1) = 1 by omega]; rfl
    · rw [blockAt_def, bitAt_cons_cons_of_le 0 _ _ _ (by omega) (by omega),
        bitAt_cons_cons_of_le 0 _ _ _ (by omega) (by omega), ← blockAt_def]; exact ih (by omega)
private lemma blockAt_cons_wordFromBlocks {m k : ℕ} (x : Bool) (blk : ℕ → Bool × Bool)
    (hk1 : 1 ≤ k) (hk2 : k ≤ m) : blockAt 1 (x :: wordFromBlocks m blk) k = blk k := by
  have hlen := wordFromBlocks_length m blk
  rw [blockAt_def, bitAt_cons_of_le 0 1 x _ (by omega) (by omega),
    bitAt_cons_of_le 0 1 x _ (by omega) (by omega), ← blockAt_def]
  exact blockAt_wordFromBlocks blk hk1 hk2
private def SpecsValid (m : ℕ) (specs : List StringSpec) : Prop :=
  (specs.map Prod.fst).Pairwise (fun x y ↦ y.1 < x.2) ∧
    (∀ sp ∈ specs, 1 ≤ sp.1.2 ∧ sp.1.2 ≤ sp.1.1 ∧ sp.1.1 ≤ m) ∧
    (∀ sp ∈ specs, sp.1.1 = sp.1.2 → sp.2 ≠ (true, false)) ∧
    specs.IsChain (fun sp₁ sp₂ ↦ sp₁.1.2 = sp₂.1.1 + 1 → (sp₁.2.2, sp₂.2.1) ≠ (true, false))
private lemma spinonsToStringSpecs_length :
    ∀ {s : List (ℕ × Bool)}, s.length % 2 = 0 → (spinonsToStringSpecs s).length = s.length / 2
  | [], _ => rfl | [_], h => by simp at h
  | _ :: _ :: rest, h => by
    simp only [List.length_cons] at h ⊢
    rw [spinonsToStringSpecs, List.length_cons, spinonsToStringSpecs_length (by omega)]; omega
private lemma spinonsToStringSpecs_fst_le :
    ∀ {s : List (ℕ × Bool)} {kMax : ℕ}, s.length % 2 = 0 → s.Pairwise spinonOrder →
      (∀ x ∈ s, x.1 ≤ kMax) → ∀ sp ∈ spinonsToStringSpecs s, sp.1.1 ≤ kMax + s.length / 2
  | [], _, _, _, _, _, h => by simp [spinonsToStringSpecs] at h
  | [_], _, h, _, _, _, _ => by simp at h
  | (kL, sL) :: (kR, sR) :: rest, kMax, hlen, hpw, hk, sp, hsp => by
    simp only [List.length_cons] at hlen; dsimp only [spinonsToStringSpecs] at hsp
    rcases List.mem_cons.mp hsp with rfl | hrest
    · have := hk (kL, sL) List.mem_cons_self; simp only [List.length_cons]; omega
    · have := spinonsToStringSpecs_fst_le (by omega)
        (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).2
        (fun x hx ↦ hk x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))) sp hrest
      simp only [List.length_cons]; omega
private lemma spinonsToStringSpecs_valid :
    ∀ {s : List (ℕ × Bool)} {m : ℕ}, s.length % 2 = 0 → s.Pairwise spinonOrder →
      (∀ sp ∈ spinonsToStringSpecs s, sp.1.1 ≤ m) → SpecsValid m (spinonsToStringSpecs s)
  | [], _, _, _, _ => ⟨.nil, by simp [spinonsToStringSpecs], by simp [spinonsToStringSpecs], .nil⟩
  | [_], _, h, _, _ => by simp at h
  | (kL, sL) :: (kR, sR) :: rest, m, hlen, hpw, hm => by
    simp only [List.length_cons] at hlen; have hmod : rest.length % 2 = 0 := by omega
    have hpw1 := List.pairwise_cons.mp hpw; have hpw2 := List.pairwise_cons.mp hpw1.2
    have ih := spinonsToStringSpecs_valid hmod hpw2.2
      fun sp hsp ↦ hm sp (List.mem_cons_of_mem _ hsp)
    have hLR := hpw1.1 (kR, sR) List.mem_cons_self; have hkle : kR ≤ kL := spinonOrder_fst_le hLR
    have hu_le : kL + (rest.length / 2 + 1) ≤ m := hm _ List.mem_cons_self
    refine ⟨?_, fun sp hsp ↦ ?_, fun sp hsp ↦ ?_, ?_⟩
    · dsimp only [spinonsToStringSpecs]; rw [List.map_cons, List.pairwise_cons]
      refine ⟨fun x hx ↦ ?_, ih.1⟩; obtain ⟨sp, hsp, rfl⟩ := List.mem_map.mp hx
      have := spinonsToStringSpecs_fst_le hmod hpw2.2
        (fun y hy ↦ spinonOrder_fst_le (hpw2.1 y hy)) sp hsp; dsimp only; omega
    · rcases List.mem_cons.mp hsp with rfl | hsp'
      · dsimp only; exact ⟨by omega, by omega, hu_le⟩
      · exact ih.2.1 sp hsp'
    · rcases List.mem_cons.mp hsp with rfl | hsp'
      · intro huv htf; obtain ⟨rfl, rfl⟩ := Prod.mk.inj htf; dsimp only at huv
        rcases hLR with hlt | ⟨_, hs⟩ <;> [omega; simp at hs]
      · exact ih.2.2.1 sp hsp'
    · dsimp only [spinonsToStringSpecs]
      cases hsr : spinonsToStringSpecs rest with
      | nil => exact List.isChain_singleton _
      | cons _ _ =>
        rw [List.isChain_cons_cons]; refine ⟨fun heq_adj ↦ ?_, hsr ▸ ih.2.2.2⟩
        rcases rest with _ | ⟨⟨kL', sL'⟩, _ | ⟨_, _⟩⟩ <;>
          try (simp [spinonsToStringSpecs] at hsr hmod; done)
        dsimp only [spinonsToStringSpecs] at hsr; obtain ⟨rfl, rfl⟩ := List.cons.inj hsr
        have hRkL' := hpw2.1 (kL', sL') List.mem_cons_self
        have : kR = kL' := by simp only [List.length_cons] at heq_adj; omega
        intro htf; obtain ⟨rfl, rfl⟩ := Prod.mk.inj htf
        rcases hRkL' with hlt | ⟨_, hs⟩ <;> [omega; simp at hs]
private lemma specBlockAt_eq_zero_one_of_not_mem {r : ℕ} :
    ∀ {specs : List StringSpec}, (∀ sp ∈ specs, sp.1.2 ≤ sp.1.1) →
      (¬ ∃ sp ∈ specs, sp.1.2 ≤ r ∧ r ≤ sp.1.1) → specBlockAt specs r = (false, true)
  | [], _, _ => rfl
  | ((u, v), (sL, sR)) :: _, hvu, hnot => by
    have hvu0 : v ≤ u := hvu _ List.mem_cons_self
    have hnh : ¬ (v ≤ r ∧ r ≤ u) := fun h ↦ hnot ⟨((u, v), (sL, sR)), List.mem_cons_self, h⟩
    dsimp only [specBlockAt]; split_ifs <;> try (exfalso; apply hnh; omega)
    exact specBlockAt_eq_zero_one_of_not_mem (fun sp hsp ↦ hvu sp (List.mem_cons_of_mem _ hsp))
      fun ⟨sp, hsp, hr⟩ ↦ hnot ⟨sp, List.mem_cons_of_mem _ hsp, hr⟩
private lemma specBlockAt_mem {m r : ℕ} :
    ∀ {specs : List StringSpec}, SpecsValid m specs → ∀ sp ∈ specs, sp.1.2 ≤ r → r ≤ sp.1.1 →
      (r = sp.1.1 →
        specBlockAt specs r = (!sp.2.1, if sp.1.1 = sp.1.2 then !sp.2.2 else false)) ∧
      (r = sp.1.2 → sp.1.2 < sp.1.1 → specBlockAt specs r = (true, !sp.2.2)) ∧
      (sp.1.2 < r → r < sp.1.1 → specBlockAt specs r = (true, false))
  | [], _, _, hsp, _, _ => by simp at hsp
  | ((u₀, v₀), (sL₀, sR₀)) :: rest, hval, sp, hsp, hvr, hru => by
    rcases List.mem_cons.mp hsp with rfl | hrest
    · dsimp only [specBlockAt] at *
      refine ⟨fun h ↦ ?_, fun h _ ↦ ?_, fun h1 h2 ↦ ?_⟩ <;> split_ifs <;> first | rfl | omega
    · have hpw := hval.1; rw [List.map_cons, List.pairwise_cons] at hpw
      have hvu0 := (hval.2.1 _ List.mem_cons_self).2.1
      have hdisj := hpw.1 sp.1 (List.mem_map.mpr ⟨sp, hrest, rfl⟩); dsimp only at hvu0 hdisj
      have ih_val : SpecsValid m rest := ⟨hpw.2, fun x hx ↦ hval.2.1 x (List.mem_cons_of_mem _ hx),
        fun x hx ↦ hval.2.2.1 x (List.mem_cons_of_mem _ hx),
        by cases rest with | nil => exact .nil | cons _ _ => exact hval.2.2.2.tail⟩
      have hskip : specBlockAt (((u₀, v₀), (sL₀, sR₀)) :: rest) r = specBlockAt rest r := by
        dsimp only [specBlockAt]; split_ifs <;> first | rfl | omega
      simpa only [hskip] using specBlockAt_mem ih_val sp hrest hvr hru
private lemma pairwise_disj_mem {α : Type*} {f : α → ℕ × ℕ} {l : List α}
    (hpw : (l.map f).Pairwise (fun x y ↦ y.1 < x.2)) {x y : α} (hx : x ∈ l) (hy : y ∈ l)
    (hne : f x ≠ f y) : (f y).1 < (f x).2 ∨ (f x).1 < (f y).2 := by
  induction l with | nil => simp at hx | cons _ _ ih =>
    rw [List.map_cons, List.pairwise_cons] at hpw
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · exact absurd rfl hne
    · exact Or.inl (hpw.1 _ (List.mem_map.mpr ⟨_, hy', rfl⟩))
    · exact Or.inr (hpw.1 _ (List.mem_map.mpr ⟨_, hx', rfl⟩))
    · exact ih hpw.2 hx' hy'
private lemma nodup_of_pw {l : List (ℕ × ℕ)} (hpw : l.Pairwise (fun x y ↦ y.1 < x.2))
    (hb : ∀ x ∈ l, x.2 ≤ x.1) : l.Nodup := by
  induction l with | nil => exact .nil | cons hd _ ih =>
    rw [List.pairwise_cons] at hpw
    exact List.nodup_cons.mpr ⟨fun hm ↦ by
      have := hpw.1 hd hm; have := hb hd List.mem_cons_self; omega,
      ih hpw.2 fun x hx ↦ hb x (List.mem_cons_of_mem _ hx)⟩
private lemma isChain_adj_of_pw {specs : List StringSpec}
    (hpw : (specs.map Prod.fst).Pairwise (fun x y ↦ y.1 < x.2))
    (hvu : ∀ sp ∈ specs, sp.1.2 ≤ sp.1.1)
    (hch : specs.IsChain (fun sp₁ sp₂ ↦ sp₁.1.2 = sp₂.1.1 + 1 → (sp₁.2.2, sp₂.2.1) ≠ (true, false)))
    {sp₁ sp₂ : StringSpec} (h1 : sp₁ ∈ specs) (h2 : sp₂ ∈ specs)
    (hadj : sp₁.1.2 = sp₂.1.1 + 1) : (sp₁.2.2, sp₂.2.1) ≠ (true, false) := by
  induction specs with | nil => simp at h1 | cons _ rest ih =>
    rw [List.map_cons, List.pairwise_cons] at hpw
    rcases List.mem_cons.mp h1 with rfl | h1' <;> rcases List.mem_cons.mp h2 with rfl | h2'
    · have := hvu _ List.mem_cons_self; omega
    · cases rest with | nil => simp at h2' | cons b _ =>
        rcases List.mem_cons.mp h2' with rfl | h2''
        · exact (List.isChain_cons_cons.mp hch).1 hadj
        · have hpw2 := hpw.2; rw [List.map_cons, List.pairwise_cons] at hpw2
          have := hpw2.1 _ (List.mem_map.mpr ⟨_, h2'', rfl⟩)
          have := hvu b (List.mem_cons_of_mem _ List.mem_cons_self)
          have := hpw.1 _ (List.mem_map.mpr ⟨b, List.mem_cons_self, rfl⟩); omega
    · have := hpw.1 _ (List.mem_map.mpr ⟨_, h1', rfl⟩)
      have := hvu _ (List.mem_cons_of_mem _ h1'); have := hvu _ List.mem_cons_self; omega
    · exact ih hpw.2 (fun x hx ↦ hvu x (List.mem_cons_of_mem _ hx))
        (by cases rest with | nil => exact .nil | cons _ _ => exact hch.tail) h1' h2'
private lemma specsValid_adj_spot {a : Fin 2} {w : List Bool} {m : ℕ} {specs : List StringSpec}
    (hval : SpecsValid m specs) (hblk : ∀ r, 1 ≤ r → r ≤ m → blockAt a w r = specBlockAt specs r)
    {sp₁ sp₂ : StringSpec} (h1 : sp₁ ∈ specs) (h2 : sp₂ ∈ specs) (heq : sp₁.1.2 = sp₂.1.1 + 1) :
    isBlockSpot01 a w sp₁.1.2 := by
  have hb1 := hval.2.1 sp₁ h1; have hb2 := hval.2.1 sp₂ h2
  have hadj := isChain_adj_of_pw hval.1 (fun x hx ↦ (hval.2.1 x hx).2.1) hval.2.2.2 h1 h2 heq
  rcases sp₁ with ⟨⟨u₁, v₁⟩, ⟨sL₁, sR₁⟩⟩; rcases sp₂ with ⟨⟨u₂, v₂⟩, ⟨sL₂, sR₂⟩⟩
  dsimp only at heq hb1 hb2 hadj
  have hm1 := specBlockAt_mem hval ((u₁, v₁), (sL₁, sR₁)) h1 le_rfl hb1.2.1; dsimp only at hm1
  have hblk_v₁ : blockAt a w v₁ = (if u₁ = v₁ then !sL₁ else true, !sR₁) := by
    rw [hblk v₁ hb1.1 (by omega)]; by_cases huv1 : u₁ = v₁
    · rw [hm1.1 huv1.symm, ite_eq_left huv1, ite_eq_left huv1]
    · rw [hm1.2.1 rfl (by omega), ite_eq_right huv1]
  have hblk1 : blockAt a w v₁ ≠ (false, true) := by
    rw [hblk_v₁]; split_ifs with huv1
    · intro h; obtain ⟨_, _⟩ := Prod.mk.inj h
      exact hval.2.2.1 _ h1 huv1 (by cases sL₁ <;> cases sR₁ <;> simp_all)
    · simp
  have hbp : bitAt a w (2 * v₁ - 2) = !sL₂ := by
    have hf := congrArg Prod.fst (hblk u₂ (by omega) hb2.2.2)
    rw [show 2 * v₁ - 2 = 2 * u₂ by omega, ← blockAt_fst, hf]
    exact congrArg Prod.fst ((specBlockAt_mem hval _ h2 hb2.2.1 le_rfl).1 rfl)
  have hbv : bitAt a w (2 * v₁ - 1) = !sR₁ := by
    have := congrArg Prod.snd hblk_v₁; rwa [blockAt_snd] at this
  rw [isBlockSpot01_def]; refine ⟨hb1.1, hblk1, ?_⟩
  rw [hbv, hbp]; cases hsr : sR₁ <;> cases hsl : sL₂ <;> simp_all
private lemma isString_of_specsValid {a : Fin 2} {w : List Bool} {m : ℕ} {specs : List StringSpec}
    (hval : SpecsValid m specs) (hlen : w.length / 2 = m)
    (hblk : ∀ r, 1 ≤ r → r ≤ m → blockAt a w r = specBlockAt specs r)
    {sp : StringSpec} (hsp : sp ∈ specs) : IsString a w sp.1.1 sp.1.2 := by
  rcases sp with ⟨⟨u, v⟩, ⟨sL, sR⟩⟩
  obtain ⟨hv1, hvu, hum⟩ := hval.2.1 ((u, v), (sL, sR)) hsp; dsimp only at hv1 hvu hum
  have hvu_all : ∀ x ∈ specs, x.1.2 ≤ x.1.1 := fun x hx ↦ (hval.2.1 x hx).2.1
  have hno : ∀ k, v ≤ k → k ≤ u → blockAt a w k ≠ (false, true) := fun k hk1 hk2 ↦ by
    rw [hblk k (by omega) (by omega)]
    have hm := specBlockAt_mem hval ((u, v), (sL, sR)) hsp hk1 hk2; dsimp only at hm
    by_cases hku : k = u
    · rw [hm.1 hku]; intro h; obtain ⟨_, h2⟩ := Prod.mk.inj h; split_ifs at h2 with huv
      exact hval.2.2.1 _ hsp huv (by cases sL <;> cases sR <;> simp_all)
    · by_cases hkv : k = v <;>
        [rw [hm.2.1 hkv (by omega)]; rw [hm.2.2 (by omega) (by omega)]] <;> simp
  have hns : ∀ k, v < k → k ≤ u → ¬ isBlockSpot01 a w k := fun k hk1 hk2 hsp01 ↦ by
    have hk_b := specBlockAt_mem hval ((u, v), (sL, sR)) hsp (by dsimp only; omega) hk2
    have hp_b := specBlockAt_mem hval ((u, v), (sL, sR)) hsp (by dsimp only; omega)
      (by dsimp only; omega : k - 1 ≤ ((u, v), (sL, sR)).1.1); dsimp only at hk_b hp_b
    have hb1 : bitAt a w (2 * k - 1) = false := by
      have h2 := congrArg Prod.snd (hblk k (by omega) (by omega)); rw [blockAt_snd] at h2; rw [h2]
      by_cases hku : k = u; · rw [hk_b.1 hku, ite_eq_right (by omega)]
      · rw [hk_b.2.2 hk1 (by omega)]
    have hb2 : bitAt a w (2 * k - 2) = true := by
      have h1 := congrArg Prod.fst (hblk (k - 1) (by omega) (by omega))
      rw [blockAt_fst, show 2 * (k - 1) = 2 * k - 2 by omega] at h1; rw [h1]
      by_cases hkv : k - 1 = v; · rw [hp_b.2.1 hkv (by omega)]
      · rw [hp_b.2.2 (by omega) (by omega)]
    rcases ((isBlockSpot01_def a w k).mp hsp01).2.2 with h | h <;>
      [rw [hb1] at h; rw [hb2] at h] <;> simp at h
  have hL : v = 1 ∨ blockAt a w (v - 1) = (false, true) ∨ isBlockSpot01 a w v := by
    by_cases hv_eq : v = 1; · exact Or.inl hv_eq
    · by_cases hex : ∃ sp' ∈ specs, sp'.1.2 ≤ v - 1 ∧ v - 1 ≤ sp'.1.1
      · obtain ⟨⟨⟨u', v'⟩, ⟨sL', sR'⟩⟩, hsp', _, _⟩ := hex; dsimp only at *
        have hlt := (pairwise_disj_mem hval.1 hsp hsp' (fun e ↦ by cases e; omega)).resolve_right
          (by dsimp; omega)
        dsimp only at hlt
        exact Or.inr (Or.inr (specsValid_adj_spot hval hblk hsp hsp' (by dsimp; omega)))
      · exact Or.inr (Or.inl ((hblk (v - 1) (by omega) (by omega)).trans
          (specBlockAt_eq_zero_one_of_not_mem hvu_all hex)))
  have hR : u = w.length / 2 ∨ blockAt a w (u + 1) = (false, true) ∨ isBlockSpot01 a w (u + 1) := by
    rw [hlen]; by_cases hu_eq : u = m; · exact Or.inl hu_eq
    · by_cases hex : ∃ sp' ∈ specs, sp'.1.2 ≤ u + 1 ∧ u + 1 ≤ sp'.1.1
      · obtain ⟨⟨⟨u', v'⟩, ⟨sL', sR'⟩⟩, hsp', _, _⟩ := hex; dsimp only at *
        have hlt := (pairwise_disj_mem hval.1 hsp hsp' (fun e ↦ by cases e; omega)).resolve_left
          (by dsimp; omega)
        dsimp only at hlt; exact Or.inr (Or.inr ((show v' = u + 1 by omega) ▸
          specsValid_adj_spot hval hblk hsp' hsp (by dsimp; omega)))
      · exact Or.inr (Or.inl ((hblk (u + 1) (by omega) (by omega)).trans
          (specBlockAt_eq_zero_one_of_not_mem hvu_all hex)))
  dsimp only; exact isString_iff_boundaries.mpr ⟨hv1, hvu, by omega, hno, hns, hL, hR⟩
private lemma stringsOfWord_eq_of_specsValid {a : Fin 2} {w : List Bool} {m : ℕ}
    {specs : List StringSpec} (hval : SpecsValid m specs) (hlen : w.length / 2 = m)
    (hblk : ∀ r, 1 ≤ r → r ≤ m → blockAt a w r = specBlockAt specs r) :
    stringsOfWord a w = specs.map Prod.fst := by
  have hmem_iff : ∀ uv : ℕ × ℕ, uv ∈ stringsOfWord a w ↔ uv ∈ specs.map Prod.fst :=
      fun ⟨u', v'⟩ ↦ by
    refine ⟨fun hmem ↦ ?_, fun hmem ↦ ?_⟩
    · have hb := stringsOfWord_bounds a w (u', v') hmem
      have hne := ((isString_def a w u' v').mp
        (mem_stringsOfWord_iff.mp hmem)).2.2.2.1 v' le_rfl hb.2.1
      obtain ⟨sp, hsp, _, _⟩ : ∃ sp ∈ specs, sp.1.2 ≤ v' ∧ v' ≤ sp.1.1 := by
        by_contra hnot; exact hne ((hblk v' hb.1 (by omega)).trans
          (specBlockAt_eq_zero_one_of_not_mem (fun sp hsp ↦ (hval.2.1 sp hsp).2.1) hnot))
      have hsp_in := mem_stringsOfWord_iff.mpr (isString_of_specsValid hval hlen hblk hsp)
      have heq : (u', v') = sp.1 := by
        by_contra hne_pair
        have hlt := pairwise_disj_mem (f := fun x : ℕ × ℕ ↦ x)
          (by simpa using stringsOfWord_pairwise a w) hmem hsp_in hne_pair
        dsimp only at hlt; rcases hlt with h | h <;> omega
      rw [heq]; exact List.mem_map.mpr ⟨sp, hsp, rfl⟩
    · obtain ⟨sp, hsp, heq⟩ := List.mem_map.mp hmem
      rw [← heq]; exact mem_stringsOfWord_iff.mpr (isString_of_specsValid hval hlen hblk hsp)
  have hnd1 := nodup_of_pw (stringsOfWord_pairwise a w) fun x hx ↦
    (stringsOfWord_bounds a w x hx).2.1
  have hnd2 := nodup_of_pw hval.1 fun x hx ↦
    let ⟨sp, hsp, e⟩ := List.mem_map.mp hx; e ▸ (hval.2.1 sp hsp).2.1
  refine ((List.perm_ext_iff_of_nodup hnd1 hnd2).mpr hmem_iff).eq_of_pairwise ?_
    (stringsOfWord_pairwise a w) hval.1
  intro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ h1 h2 hlt1 hlt2
  have := (stringsOfWord_bounds a w (u₁, v₁) h1).2.1
  have := (stringsOfWord_bounds a w (u₂, v₂) ((hmem_iff (u₂, v₂)).mpr h2)).2.1
  dsimp only at hlt1 hlt2; omega
private lemma stringSpinons_spinonsToStringSpecs {a : Fin 2} {w : List Bool} {m : ℕ}
    {specs₀ : List StringSpec} (hval₀ : SpecsValid m specs₀)
    (hblk₀ : ∀ r, 1 ≤ r → r ≤ m → blockAt a w r = specBlockAt specs₀ r) :
    ∀ {s : List (ℕ × Bool)}, s.length % 2 = 0 → (∀ sp ∈ spinonsToStringSpecs s, sp ∈ specs₀) →
      stringSpinons a w ((spinonsToStringSpecs s).map Prod.fst) = s
  | [], _, _ => rfl | [_], h, _ => by simp at h
  | (kL, sL) :: (kR, sR) :: rest, hlen, hsub => by
    simp only [List.length_cons] at hlen; have hmod : rest.length % 2 = 0 := by omega
    dsimp only [spinonsToStringSpecs] at hsub ⊢
    let i := rest.length / 2 + 1; let u := kL + i; let v := kR + i
    have hsp_mem := hsub _ List.mem_cons_self; have hsp_b := hval₀.2.1 ((u, v), (sL, sR)) hsp_mem
    dsimp only at hsp_b
    have hbu : bitAt a w (2 * u) = !sL := by
      have h1 := congrArg Prod.fst (hblk₀ u (by omega) hsp_b.2.2); rw [blockAt_fst] at h1
      exact h1.trans (congrArg Prod.fst ((specBlockAt_mem hval₀ ((u, v), (sL, sR)) hsp_mem
        hsp_b.2.1 le_rfl).1 rfl))
    have hbv : bitAt a w (2 * v - 1) = !sR := by
      have h2 := congrArg Prod.snd (hblk₀ v hsp_b.1 (by omega)); rw [blockAt_snd] at h2
      have hm := specBlockAt_mem hval₀ ((u, v), (sL, sR)) hsp_mem le_rfl hsp_b.2.1
      dsimp only at hm
      by_cases huv : u = v; · rw [hm.1 huv.symm, ite_eq_left huv] at h2; exact h2
      · rw [hm.2.1 rfl (by omega)] at h2; exact h2
    have ih := stringSpinons_spinonsToStringSpecs hval₀ hblk₀ hmod
      fun sp hsp ↦ hsub sp (List.mem_cons_of_mem _ hsp)
    rw [List.map_cons, stringSpinons_cons, List.length_map, spinonsToStringSpecs_length hmod,
      hbu, hbv, Bool.not_not, Bool.not_not, ih, show u - i = kL by omega, show v - i = kR by omega]

private lemma spinonsToWord_props {a : Fin 2} {s : List (ℕ × Bool)} {N : ℕ}
    (hlen : s.length = 2 * N + a.val) (hpw : s.Pairwise spinonOrder) :
    IsCanonWord a (spinonsToWord a s) ∧ spinonContent a (spinonsToWord a s) = s := by
  obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> [left; right] <;> rfl
  · simp only [Fin.val_zero, add_zero] at hlen; have hmod : s.length % 2 = 0 := by omega
    let specs := spinonsToStringSpecs s; let m := match specs with | [] => 0 | sp :: _ => sp.1.1
    have hm_bound : ∀ sp ∈ specs, sp.1.1 ≤ m := fun sp hsp ↦ by
      rcases s with _ | ⟨⟨kL, sL⟩, _ | ⟨⟨kR, sR⟩, rest⟩⟩ <;>
        try (simp [specs, spinonsToStringSpecs] at hsp hmod; done)
      have h1 := spinonsToStringSpecs_fst_le hmod hpw (fun x hx ↦ (List.mem_cons.mp hx).elim
        (fun e ↦ e ▸ le_rfl) (fun h ↦ spinonOrder_fst_le ((List.pairwise_cons.mp hpw).1 x h)))
        sp hsp
      simp only [m, specs, spinonsToStringSpecs, List.length_cons] at h1 ⊢; omega
    have hval := spinonsToStringSpecs_valid hmod hpw hm_bound
    have hblk : ∀ r, 1 ≤ r → r ≤ m → blockAt 0 (spinonsToWord 0 s) r = specBlockAt specs r :=
      fun _ hr1 hr2 ↦ blockAt_wordFromBlocks (specBlockAt specs) hr1 hr2
    have hw_len : (spinonsToWord 0 s).length = 2 * m := wordFromBlocks_length m (specBlockAt specs)
    have hcanon : IsCanonWord 0 (spinonsToWord 0 s) := by
      refine (isCanonWord_iff 0 _).mpr ⟨by rw [hw_len]; omega, ?_⟩
      rcases s with _ | ⟨⟨kL, sL⟩, _ | ⟨⟨kR, sR⟩, rest⟩⟩
      · simp [spinonsToWord, spinonsToStringSpecs, wordFromBlocks]
      · simp at hmod
      · have hm_h : ((kL + (rest.length / 2 + 1), kR + (rest.length / 2 + 1)),
            (sL, sR)) ∈ specs := List.mem_cons_self
        have hum : 1 ≤ m := (hval.2.1 _ hm_h).1.trans (hval.2.1 _ hm_h).2.1
        dsimp only [spinonsToWord]; rw [head_two_wordFromBlocks hum]; intro ⟨t, ht⟩
        have hblk_m := (specBlockAt_mem hval _ hm_h (hval.2.1 _ hm_h).2.1 le_rfl).1 rfl
        change specBlockAt specs m = _ at hblk_m; rw [hblk_m] at ht; dsimp only at ht
        have hhead1 : false = !sL := (List.cons.inj ht).1
        have hhead2 : true = (if kL + (rest.length / 2 + 1) = kR + (rest.length / 2 + 1)
            then !sR else false) := (List.cons.inj (List.cons.inj ht).2).1
        split_ifs at hhead2 with huv
        · exact hval.2.2.1 _ hm_h huv (by cases sL <;> cases sR <;>
            first | rfl | exact Bool.noConfusion hhead1 | exact Bool.noConfusion hhead2)
    exact ⟨hcanon, by rw [spinonContent_zero, stringsOfWord_eq_of_specsValid hval
      (by rw [hw_len]; omega) hblk, stringSpinons_spinonsToStringSpecs hval hblk hmod fun _ h ↦ h]⟩
  · simp only [Fin.val_one] at hlen; rcases s with _ | ⟨⟨kTop, sTop⟩, tail⟩; · simp at hlen
    simp only [List.length_cons] at hlen; have hmod : tail.length % 2 = 0 := by omega
    have hpw_cons := List.pairwise_cons.mp hpw
    let specs := spinonsToStringSpecs tail; let m := kTop + specs.length
    have hm_len : specs.length = tail.length / 2 := spinonsToStringSpecs_length hmod
    have htop_bound : ∀ sp ∈ specs, sp.1.1 ≤ m := fun sp hsp ↦ by
      have := spinonsToStringSpecs_fst_le hmod hpw_cons.2
        (fun x hx ↦ spinonOrder_fst_le (hpw_cons.1 x hx)) sp hsp
      dsimp only [m]; rw [hm_len]; exact this
    have hval := spinonsToStringSpecs_valid hmod hpw_cons.2 htop_bound
    have hblk : ∀ r, 1 ≤ r → r ≤ m →
        blockAt 1 (spinonsToWord 1 ((kTop, sTop) :: tail)) r = specBlockAt specs r :=
      fun _ hr1 hr2 ↦ blockAt_cons_wordFromBlocks (!sTop) (specBlockAt specs) hr1 hr2
    have hw_len : (spinonsToWord 1 ((kTop, sTop) :: tail)).length = 2 * m + 1 := by
      dsimp only [spinonsToWord]
      rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0), List.length_cons, wordFromBlocks_length]
    have hcanon : IsCanonWord 1 (spinonsToWord 1 ((kTop, sTop) :: tail)) := by
      refine (isCanonWord_iff 1 _).mpr ⟨by rw [hw_len]; omega, ?_⟩
      dsimp only [spinonsToWord]; rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
      rcases Nat.eq_zero_or_pos m with hm0 | hmpos
      · have hm0' : kTop + specs.length = 0 := hm0
        rw [hm0', wordFromBlocks]; intro ⟨_, ht⟩; have := congrArg List.length ht; simp at this
      · rw [head_two_wordFromBlocks (by omega : 1 ≤ kTop + specs.length)]; intro ⟨t, ht⟩
        have hhead1 : false = !sTop := (List.cons.inj ht).1
        have hhead2 : true = (specBlockAt specs m).1 := (List.cons.inj (List.cons.inj ht).2).1
        have h_sTop : sTop = true := by cases sTop <;> [exact Bool.noConfusion hhead1; rfl]
        by_cases hex : ∃ sp ∈ specs, sp.1.2 ≤ m ∧ m ≤ sp.1.1
        · obtain ⟨sp, hsp, hsp1, hsp2⟩ := hex
          have hsp_m : sp.1.1 = m := le_antisymm (htop_bound sp hsp) hsp2
          rcases tail with _ | ⟨⟨kL, sL⟩, _ | ⟨⟨kR, sR⟩, rest⟩⟩ <;>
            try (simp [specs, spinonsToStringSpecs] at hsp hmod; done)
          have hmem0 : ((kL + (rest.length / 2 + 1), kR + (rest.length / 2 + 1)),
              (sL, sR)) ∈ specs := List.mem_cons_self
          have hsp_head : sp = ((kL + (rest.length / 2 + 1), kR + (rest.length / 2 + 1)),
              (sL, sR)) := (List.mem_cons.mp hsp).elim id fun hr ↦ by
            have hpw_sp := hval.1; dsimp only [specs, spinonsToStringSpecs] at hpw_sp
            rw [List.map_cons, List.pairwise_cons] at hpw_sp
            have := hpw_sp.1 sp.1 (List.mem_map.mpr ⟨sp, hr, rfl⟩)
            have := (hval.2.1 _ hmem0).2; dsimp only at *; omega
          have hk_eq : kTop = kL := by
            rw [hsp_head] at hsp_m
            have : specs.length = rest.length / 2 + 1 := by
              rw [hm_len]; simp only [List.length_cons]; omega
            dsimp only [m] at hsp_m; rw [this] at hsp_m; omega
          have hsL_t : sL = true := by
            rcases hpw_cons.1 (kL, sL) List.mem_cons_self with hlt | ⟨_, hs⟩ <;>
              [omega; (rw [h_sTop] at hs; simpa using hs)]
          have hm_b := (specBlockAt_mem hval sp hsp hsp1 hsp2).1 hsp_m.symm
          rw [hm_b, hsp_head] at hhead2; dsimp only at hhead2; rw [hsL_t] at hhead2
          exact Bool.noConfusion hhead2
        · have hzero := specBlockAt_eq_zero_one_of_not_mem (fun sp hsp ↦ (hval.2.1 sp hsp).2.1) hex
          rw [hzero] at hhead2; exact Bool.noConfusion hhead2
    refine ⟨hcanon, ?_⟩
    have hstr := stringsOfWord_eq_of_specsValid hval (by rw [hw_len]; omega) hblk
    rw [spinonContent_one, hstr, stringSpinons_spinonsToStringSpecs hval hblk hmod fun _ h ↦ h,
      show (spinonsToWord 1 ((kTop, sTop) :: tail)).length / 2 = m by rw [hw_len]; omega,
      List.length_map]
    dsimp only [spinonsToWord]; rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
    have htop : bitAt 1 ((!sTop) :: wordFromBlocks (kTop + specs.length) (specBlockAt specs))
        (2 * (kTop + specs.length) + 1) = !sTop := by
      rw [bitAt_of_mem 1 _ (by omega) (by rw [List.length_cons, wordFromBlocks_length])]
      simp only [List.length_cons, wordFromBlocks_length, Nat.sub_self, List.getElem_cons_zero]
    change (kTop + specs.length - specs.length, !bitAt 1 ((!sTop) ::
      wordFromBlocks (kTop + specs.length) (specBlockAt specs))
      (2 * (kTop + specs.length) + 1)) :: tail = (kTop, sTop) :: tail
    rw [htop, Bool.not_not, Nat.add_sub_cancel]
private lemma stringsOfWord_eq_of_stringSpinons_eq {a : Fin 2} {w₁ w₂ : List Bool} :
    ∀ {l₁ l₂ : List (ℕ × ℕ)}, l₁.Pairwise (fun uv₁ uv₂ ↦ uv₂.1 < uv₁.2) →
      l₂.Pairwise (fun uv₁ uv₂ ↦ uv₂.1 < uv₁.2) →
      (∀ uv ∈ l₁, 1 ≤ uv.2 ∧ uv.2 ≤ uv.1) → (∀ uv ∈ l₂, 1 ≤ uv.2 ∧ uv.2 ≤ uv.1) →
      stringSpinons a w₁ l₁ = stringSpinons a w₂ l₂ → l₁ = l₂
  | [], [], _, _, _, _, _ => rfl | [], (_, _) :: _, _, _, _, _, h => by simp at h
  | (_, _) :: _, [], _, _, _, _, h => by simp at h
  | (u₁, v₁) :: r₁, (u₂, v₂) :: r₂, hp1, hp2, hb1, hb2, h => by
    have hlen : r₁.length = r₂.length := by have := congrArg List.length h; simp at this; omega
    have := length_le_snd_of_strings_pairwise hp1 hb1 u₁ v₁ r₁ rfl
    have := length_le_snd_of_strings_pairwise hp2 hb2 u₂ v₂ r₂ rfl
    have := (hb1 (u₁, v₁) List.mem_cons_self).2; have := (hb2 (u₂, v₂) List.mem_cons_self).2
    simp only [stringSpinons_cons, List.cons.injEq, Prod.mk.injEq] at h
    rw [show u₁ = u₂ by omega, show v₁ = v₂ by omega,
      stringsOfWord_eq_of_stringSpinons_eq (List.pairwise_cons.mp hp1).2
        (List.pairwise_cons.mp hp2).2 (fun x hx ↦ hb1 x (List.mem_cons_of_mem _ hx))
        (fun x hx ↦ hb2 x (List.mem_cons_of_mem _ hx)) h.2.2]
private lemma bitAt_eq_of_stringSpinons_eq {a : Fin 2} {w₁ w₂ : List Bool} :
    ∀ {l : List (ℕ × ℕ)}, stringSpinons a w₁ l = stringSpinons a w₂ l →
      ∀ uv ∈ l, bitAt a w₁ (2 * uv.1) = bitAt a w₂ (2 * uv.1) ∧
        bitAt a w₁ (2 * uv.2 - 1) = bitAt a w₂ (2 * uv.2 - 1)
  | [], _, _, h => by simp at h
  | (u, v) :: _, h, uv, huv => by
    simp only [stringSpinons_cons, List.cons.injEq, Prod.mk.injEq] at h
    rcases List.mem_cons.mp huv with rfl | hrest
    · exact ⟨by cases h1 : bitAt a w₁ (2 * u) <;> cases h2 : bitAt a w₂ (2 * u) <;> simp_all,
        by cases h1 : bitAt a w₁ (2 * v - 1) <;> cases h2 : bitAt a w₂ (2 * v - 1) <;> simp_all⟩
    · exact bitAt_eq_of_stringSpinons_eq h.2.2 uv hrest
private lemma top_eq_strings_fst_of_canon_zero {w : List Bool} (hc : IsCanonWord 0 w) :
    match stringsOfWord 0 w with | [] => w.length / 2 = 0 | (u, _) :: _ => w.length / 2 = u := by
  obtain ⟨hmod, hno⟩ := (isCanonWord_iff 0 w).mp hc
  have hcontra : (¬ ∃ uv ∈ stringsOfWord 0 w, uv.2 ≤ w.length / 2 ∧ w.length / 2 ≤ uv.1) →
      w.length / 2 = 0 := fun hnot ↦ by
    by_contra hne
    have hblk := (blockAt_eq_zero_one_of_not_in_strings (Nat.pos_of_ne_zero hne) le_rfl).mp hnot
    rcases w with _ | ⟨x, _ | ⟨y, t⟩⟩ <;> try (simp at hne hmod; done)
    have hbx := bitAt_eq_getElem_of_sub_eq (a := 0) (w := x :: y :: t)
      (j := 2 * ((x :: y :: t).length / 2)) (idx := 0) (by simp at hmod ⊢; omega)
      (by simp at hmod ⊢; omega) (by simp at hmod ⊢; omega)
    have hby := bitAt_eq_getElem_of_sub_eq (a := 0) (w := x :: y :: t)
      (j := 2 * ((x :: y :: t).length / 2) - 1) (idx := 1) (by simp at hmod ⊢; omega)
      (by simp at hmod ⊢; omega) (by simp at hmod ⊢; omega)
    rw [blockAt_def, hbx, hby, Prod.mk.injEq] at hblk
    exact hno ⟨t, by
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hblk
      rw [hblk.1, hblk.2]; rfl⟩
  cases hst : stringsOfWord 0 w with | nil => exact hcontra (by simp [hst]) | cons p _ =>
    rcases p with ⟨u, v⟩
    have hb := stringsOfWord_bounds 0 w; have hpw := stringsOfWord_pairwise 0 w; rw [hst] at hb hpw
    have hu_le := (hb (u, v) List.mem_cons_self).2.2; by_contra hne
    have hm0 := hcontra fun ⟨uv, huv, _, hu1⟩ ↦ by
      rw [hst, List.mem_cons] at huv; rcases huv with rfl | huv'
      · omega
      · have := (List.pairwise_cons.mp hpw).1 uv huv'
        have := (hb (u, v) List.mem_cons_self).2.1; omega
    have := (hb (u, v) List.mem_cons_self).1; omega
theorem eq_of_spinonContent_eq {a : Fin 2} {w₁ w₂ : List Bool}
    (hc₁ : IsCanonWord a w₁) (hc₂ : IsCanonWord a w₂)
    (heq : spinonContent a w₁ = spinonContent a w₂) : w₁ = w₂ := by
  have hsp : stringSpinons a w₁ (stringsOfWord a w₁) = stringSpinons a w₂ (stringsOfWord a w₂) := by
    obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> [left; right] <;> rfl
    · simpa only [spinonContent_zero] using heq
    · simpa only [spinonContent_one, List.cons.injEq] using (List.cons.inj heq).2
  have hstr : stringsOfWord a w₁ = stringsOfWord a w₂ :=
    stringsOfWord_eq_of_stringSpinons_eq (stringsOfWord_pairwise a w₁) (stringsOfWord_pairwise a w₂)
      (fun x hx ↦ ⟨(stringsOfWord_bounds a w₁ x hx).1, (stringsOfWord_bounds a w₁ x hx).2.1⟩)
      (fun x hx ↦ ⟨(stringsOfWord_bounds a w₂ x hx).1, (stringsOfWord_bounds a w₂ x hx).2.1⟩) hsp
  rw [hstr] at hsp
  have hm_eq : w₁.length / 2 = w₂.length / 2 := by
    obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> [left; right] <;> rfl
    · have ht1 := top_eq_strings_fst_of_canon_zero hc₁
      have ht2 := top_eq_strings_fst_of_canon_zero hc₂; rw [hstr] at ht1
      rcases hsw : stringsOfWord 0 w₂ with _ | ⟨⟨u, _⟩, _⟩ <;> rw [hsw] at ht1 ht2 <;> omega
    · rw [spinonContent_one, spinonContent_one, List.cons.injEq, Prod.mk.injEq] at heq
      have hlen_str := congrArg List.length hstr
      have h1 := length_le_of_strings_pairwise
        (stringsOfWord_pairwise 1 w₁) (stringsOfWord_bounds 1 w₁)
      have h2 := length_le_of_strings_pairwise
        (stringsOfWord_pairwise 1 w₂) (stringsOfWord_bounds 1 w₂)
      omega
  have hlen : w₁.length = w₂.length := by
    have := ((isCanonWord_iff a w₁).mp hc₁).1; have := ((isCanonWord_iff a w₂).mp hc₂).1; omega
  refine List.ext_getElem hlen fun idx hi1 hi2 ↦ ?_; let j := w₁.length - idx
  suffices hbit : bitAt a w₁ j = bitAt a w₂ j from
    (bitAt_eq_getElem_of_sub_eq (a := a) (by omega) (by omega)
      (show w₁.length - j = idx by omega)).symm.trans (hbit.trans
        (bitAt_eq_getElem_of_sub_eq (a := a) (by omega) (by omega)
          (show w₂.length - j = idx by omega)))
  by_cases hj_top : j = 2 * (w₁.length / 2) + 1
  · obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> [left; right] <;> rfl
    · have := ((isCanonWord_iff 0 w₁).mp hc₁).1; omega
    · rw [spinonContent_one, spinonContent_one, List.cons.injEq, Prod.mk.injEq] at heq
      have htop := heq.1.2; rw [hj_top, hm_eq]
      cases h1 : bitAt 1 w₁ (2 * (w₂.length / 2) + 1) <;>
        cases h2 : bitAt 1 w₂ (2 * (w₂.length / 2) + 1) <;> simp_all
  · have hj_le : j ≤ 2 * (w₁.length / 2) := by
      have := ((isCanonWord_iff a w₁).mp hc₁).1; have := a.isLt; omega
    let k := (j + 1) / 2
    have hk1 : 1 ≤ k := by omega
    have hk2 : k ≤ w₁.length / 2 := by omega
    suffices hblk : blockAt a w₁ k = blockAt a w₂ k by
      rw [blockAt_def, blockAt_def, Prod.mk.injEq] at hblk
      rcases (by omega : j = 2 * k ∨ j = 2 * k - 1) with hjeq | hjeq <;> rw [hjeq] <;>
        [exact hblk.1; exact hblk.2]
    by_cases hex : ∃ uv ∈ stringsOfWord a w₂, uv.2 ≤ k ∧ k ≤ uv.1
    · obtain ⟨⟨u, v⟩, huv, hvk, hku⟩ := hex
      have hs1 := isString_blocks_form (mem_stringsOfWord_iff.mp (hstr ▸ huv))
      have hs2 := isString_blocks_form (mem_stringsOfWord_iff.mp huv)
      have hbits := bitAt_eq_of_stringSpinons_eq hsp (u, v) huv
      rcases lt_or_eq_of_le hvk with hvk' | rfl <;> rcases lt_or_eq_of_le hku with hku' | rfl
      · rw [hs1.1 k hvk' hku', hs2.1 k hvk' hku']
      · rcases (hs1.2.1 hvk').1 with h | h <;> rcases (hs2.2.1 hvk').1 with h' | h' <;>
          simp only [blockAt_def, Prod.mk.injEq] at h h' ⊢ <;> exact ⟨hbits.1, h.2.trans h'.2.symm⟩
      · rcases (hs1.2.1 hku').2 with h | h <;> rcases (hs2.2.1 hku').2 with h' | h' <;>
          simp only [blockAt_def, Prod.mk.injEq] at h h' ⊢ <;> exact ⟨h.1.trans h'.1.symm, hbits.2⟩
      · rw [blockAt_def, blockAt_def]; exact Prod.ext hbits.1 hbits.2
    · rw [(blockAt_eq_zero_one_of_not_in_strings hk1 hk2).mp (hstr ▸ hex),
        (blockAt_eq_zero_one_of_not_in_strings hk1 (hm_eq ▸ hk2)).mp hex]
/-- Inverse map from `YoungDiagram` to `PWeightSet a`, reconstructing the canonical Kyoto path
from the sorted spinon momenta and signs of the Durfee-rectangle decomposition. -/
def partitionToSpinon (a : Fin 2) (π : YoungDiagram) : PWeightSet a :=
  let s := spinonSortedList a π; let w := spinonsToWord a s
  have hprops := spinonsToWord_props (spinonSortedList_length a π) (spinonSortedList_pairwise a π)
  have hmod : w.length % 2 = a.val := ((isCanonWord_iff a w).mp hprops.1).1
  ⟨ofWord a w hmod, by
    rw [mem_PWeightSet_iff, kyotoCrystal_φ_ofWord, kyotoCrystal_ε_ofWord]
    have hsub := wordPhi1_sub_wordEps1 w; have hdiff := spinonContent_countP_diff hmod
    rw [hprops.2, spinonSortedList_countP_true, spinonSortedList_countP_false] at hdiff; omega⟩
theorem spinonContent_partitionToSpinon (a : Fin 2) (π : YoungDiagram) :
    spinonContent a (toWord (partitionToSpinon a π).1) = spinonSortedList a π := by
  have hprops := spinonsToWord_props (spinonSortedList_length a π) (spinonSortedList_pairwise a π)
  dsimp only [partitionToSpinon]; rw [toWord_ofWord_canon _ hprops.1]; exact hprops.2
private lemma ofRowLens_ofFn_rowLen {D : YoungDiagram} {n : ℕ} (hD : D.colLen 0 ≤ n) :
    ofRowLens (List.ofFn fun i : Fin n ↦ D.rowLen i.1) ((List.pairwise_iff_getElem.mpr fun i j
      hi hj hij ↦ by simp only [List.getElem_ofFn]; exact D.rowLen_anti i j (by omega)).sortedGE) =
      D := by
  ext ⟨r, c⟩; rw [mem_cells, mem_cells, mem_ofRowLens, mem_iff_lt_rowLen]
  refine ⟨fun ⟨_, hc⟩ ↦ by simpa using hc, fun hc ↦ ⟨by
    simpa using (lt_colLen_zero_of_mem (mem_iff_lt_rowLen.mpr hc)).trans_le hD, by simpa using hc⟩⟩
private lemma filter_ofFn_const {n : ℕ} (f : Fin n → ℕ) (b₀ b : Bool) :
    (List.ofFn fun j : Fin n ↦ (f j, b₀)).filter (fun x ↦ x.2 == b) =
      if b₀ == b then List.ofFn fun j : Fin n ↦ (f j, b₀) else [] := by
  by_cases h : b₀ == b <;>
    [rw [ite_eq_left h, List.filter_eq_self]; rw [ite_eq_right h, List.filter_eq_nil_iff]] <;>
    exact fun _ hx ↦ by obtain ⟨_, rfl⟩ := List.mem_ofFn.mp hx; exact h
private lemma spinonSortedList_filter_map_fst (a : Fin 2) (π : YoungDiagram) (b : Bool) :
    ((spinonSortedList a π).filter (fun x ↦ x.2 == b)).map Prod.fst =
      if b then List.ofFn fun j : Fin (durfeeRect a π + a.val) ↦ (legDiag a π).transpose.rowLen j.1
      else List.ofFn fun j : Fin (durfeeRect a π) ↦ (wing a π).rowLen j.1 := by
  have hperm : (((spinonSortedList a π).filter (fun x ↦ x.2 == b)).map Prod.fst).Perm
      (if b then List.ofFn fun j : Fin (durfeeRect a π + a.val) ↦
          (legDiag a π).transpose.rowLen j.1
       else List.ofFn fun j : Fin (durfeeRect a π) ↦ (wing a π).rowLen j.1) := by
    have h1 := (spinonSortedList_perm a π).filter (fun x ↦ x.2 == b)
    rw [List.filter_append, filter_ofFn_const, filter_ofFn_const] at h1
    cases b <;> simp only [↓reduceIte, Bool.false_eq_true, beq_self_eq_true,
      show (true == false) = false from rfl, show (false == true) = false from rfl,
      List.nil_append, List.append_nil] at h1 ⊢ <;>
      simpa only [List.map_ofFn, Function.comp_def] using h1.map Prod.fst
  refine hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h2 h1)
    (pairwise_fst_ge_of_spinonOrder ((spinonSortedList_pairwise a π).filter _)) ?_
  cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
    rw [List.pairwise_iff_getElem] <;> intro i j hi hj hij <;> simp only [List.getElem_ofFn]
  · exact (wing a π).rowLen_anti i j (Nat.le_of_lt hij)
  · exact (legDiag a π).transpose.rowLen_anti i j (Nat.le_of_lt hij)
private lemma ofFn_rowLen_ofRowLens_eq_filter {l : List (ℕ × Bool)} (b : Bool)
    (hs : ((l.filter (·.2 == b)).map Prod.fst).SortedGE)
    {n : ℕ} (hn : n = (l.filter (·.2 == b)).length) :
    (List.ofFn fun j : Fin n ↦
        ((ofRowLens ((l.filter (·.2 == b)).map Prod.fst) hs).rowLen j.1, b)) =
      l.filter (·.2 == b) := by
  subst hn; refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  have hi' : i < ((l.filter (·.2 == b)).map Prod.fst).length := by simpa using hi
  rw [List.getElem_ofFn, rowLen_ofRowLens ⟨i, hi'⟩]; simp only [Fin.getElem_fin, List.getElem_map]
  have hmem := (List.mem_filter.mp (List.getElem_mem (by simpa using hi))).2
  exact Prod.ext rfl (beq_iff_eq.mp hmem).symm
private lemma list_perm_filter_append {α : Type*} (p : α → Bool) :
    ∀ l : List α, l.Perm (l.filter p ++ l.filter (!p ·))
  | [] => .nil | x :: t => by
    have ih := list_perm_filter_append p t
    cases hx : p x <;> simp only [List.filter_cons, hx, Bool.false_eq_true, ↓reduceIte,
      Bool.not_false, Bool.not_true]
    · exact (ih.cons x).trans List.perm_middle.symm
    · exact ih.cons x
private lemma spinonSortedList_perm_content {a : Fin 2} (p : PWeightSet a) :
    (spinonSortedList a (spinonToPartition p)).Perm (spinonContent a (toWord p.1)) := by
  let w := toWord p.1; let π := spinonToPartition p
  have hd : durfeeRect a π = (stringsOfWord a w).length := durfeeRect_ofDurfeeRectDecomp a _ _ _ _ _
  have hw : wing a π = spinonMinusDiag p := wing_ofDurfeeRectDecomp a _ _ _ _ _
  have hl : (legDiag a π).transpose = spinonPlusDiag p := by
    dsimp only [π]; rw [spinonToPartition_def, legDiag_ofDurfeeRectDecomp, transpose_transpose]
  have hfT : (List.ofFn fun j : Fin (durfeeRect a π + a.val) ↦
      ((legDiag a π).transpose.rowLen j.1, true)) = (spinonContent a w).filter (·.2) := by
    simp_rw [hl, spinonPlusDiag_def, spinonPlusMomenta_def]
    exact ofFn_rowLen_ofRowLens_eq_filter true _
      (by rw [hd, ← spinonPlusMomenta_length p.2, spinonPlusMomenta_def, List.length_map]; rfl)
  have hfF : (List.ofFn fun j : Fin (durfeeRect a π) ↦ ((wing a π).rowLen j.1, false)) =
      (spinonContent a w).filter (!·.2) := by
    simp_rw [hw, spinonMinusDiag_def, spinonMinusMomenta_def]
    exact ofFn_rowLen_ofRowLens_eq_filter false _
      (by rw [hd, ← spinonMinusMomenta_length p.2, spinonMinusMomenta_def, List.length_map]; rfl)
  have h1 := spinonSortedList_perm a π; rw [hfT, hfF] at h1
  exact h1.trans (list_perm_filter_append (·.2) (spinonContent a w)).symm
/-- Spinon bijection `PWeightSet a ≃ YoungDiagram` (Miyazawa–Takagi §7.3, `a = 0, 1`). -/
noncomputable def spinonEquiv (a : Fin 2) : PWeightSet a ≃ YoungDiagram where
  toFun := spinonToPartition
  invFun := partitionToSpinon a
  left_inv p := by
    apply Subtype.ext; let π := spinonToPartition p
    have hs_eq := (spinonSortedList_perm_content p).eq_of_pairwise
      (fun _ _ _ _ h1 h2 ↦ spinonOrder_antisymm h1 h2)
      (spinonSortedList_pairwise a π) (spinonContent_pairwise (toWord_isCanonWord p.1))
    have hprops := spinonsToWord_props (spinonSortedList_length a π) (spinonSortedList_pairwise a π)
    have hw_eq := eq_of_spinonContent_eq hprops.1 (toWord_isCanonWord p.1) (hprops.2.trans hs_eq)
    dsimp only [partitionToSpinon]; dsimp only [π] at hw_eq
    simp_rw [hw_eq]; exact ofWord_toWord p.1
  right_inv π := by
    let w := toWord (partitionToSpinon a π).1
    have hsc : spinonContent a w = spinonSortedList a π := spinonContent_partitionToSpinon a π
    have hN : (stringsOfWord a w).length = durfeeRect a π := by
      have := congrArg List.length hsc; rw [spinonContent_length, spinonSortedList_length] at this
      omega
    have hplus : spinonPlusMomenta a w = List.ofFn fun j : Fin (durfeeRect a π + a.val) ↦
        (legDiag a π).transpose.rowLen j.1 := by
      rw [spinonPlusMomenta_def, hsc]; simpa using spinonSortedList_filter_map_fst a π true
    have hminus : spinonMinusMomenta a w =
        List.ofFn fun j : Fin (durfeeRect a π) ↦ (wing a π).rowLen j.1 := by
      rw [spinonMinusMomenta_def, hsc]; simpa using spinonSortedList_filter_map_fst a π false
    have hDplus : spinonPlusDiag (partitionToSpinon a π) = (legDiag a π).transpose := by
      rw [spinonPlusDiag_def]; change ofRowLens (spinonPlusMomenta a w) _ = _; simp_rw [hplus]
      exact ofRowLens_ofFn_rowLen (by rw [colLen_transpose]; exact legDiag_rowLen_le a π)
    have hDminus : spinonMinusDiag (partitionToSpinon a π) = wing a π := by
      rw [spinonMinusDiag_def]; change ofRowLens (spinonMinusMomenta a w) _ = _; simp_rw [hminus]
      exact ofRowLens_ofFn_rowLen (wing_colLen_le a π)
    rw [spinonToPartition_def]
    change ofDurfeeRectDecomp a (stringsOfWord a w).length (spinonMinusDiag (partitionToSpinon a π))
      (spinonPlusDiag (partitionToSpinon a π)).transpose _ _ = π
    simp_rw [hN, hDminus, hDplus, transpose_transpose]; exact ofDurfeeRectDecomp_durfeeRect a π
@[simp] theorem spinonEquiv_apply {a : Fin 2} (p : PWeightSet a) :
    spinonEquiv a p = spinonToPartition p := (rfl)
@[simp] theorem spinonEquiv_symm_apply (a : Fin 2) (π : YoungDiagram) :
    (spinonEquiv a).symm π = partitionToSpinon a π := (rfl)
theorem card_spinonEquiv {a : Fin 2} (p : PWeightSet a) :
    (spinonEquiv a p).card = leftEnergy p.1 := by rw [spinonEquiv_apply, card_spinonToPartition]
theorem leftEnergy_spinonEquiv_symm (a : Fin 2) (π : YoungDiagram) :
    leftEnergy ((spinonEquiv a).symm π).1 = π.card := by
  have hc := card_spinonEquiv ((spinonEquiv a).symm π)
  rw [(spinonEquiv a).apply_symm_apply] at hc; exact hc.symm
/-! ### 5. Verification on Example 3 (`λ = (15, 10, 6, 3, 2, 1, 1)`) -/
private lemma spinonEquiv_eq_ofRowLens_of_content {a : Fin 2} (p : PWeightSet a)
    {s : List (ℕ × Bool)} (d R C : ℕ) {wA wB wL : List ℕ}
    {hwA : wA.SortedGE} {hwB : wB.SortedGE} {hwL : wL.SortedGE}
    (hsc : spinonContent a (toWord p.1) = s) (hd : s.length = 2 * d + a.val)
    (hm : (s.filter (!·.2)).map Prod.fst = wA) (hp : (s.filter (·.2)).map Prod.fst = wB)
    (hBnd : d ≤ R ∧ wA.length ≤ R ∧ wL.length ≤ R ∧
      (∀ i (hi : i < wA.length), d + a.val + wA[i] ≤ C) ∧ d + a.val ≤ C ∧
      (∀ i (hi : i < wB.length), d + wB[i] ≤ R) ∧ wB.length ≤ C ∧
      (∀ i (hi : i < wL.length), wL[i] ≤ C))
    (hcheck : ∀ r : Fin R, ∀ c : Fin C, (r.1 < d ∧ c.1 < d + a.val ∨
        (d + a.val ≤ c.1 ∧ ∃ h : r.1 < wA.length, c.1 - (d + a.val) < wA[r.1]) ∨
        (d ≤ r.1 ∧ ∃ h : c.1 < wB.length, r.1 - d < wB[c.1])) ↔
      (∃ h : r.1 < wL.length, c.1 < wL[r.1])) :
    spinonEquiv a p = ofRowLens wL hwL := by
  have hd' : (stringsOfWord a (toWord p.1)).length = d := by
    have h := congrArg List.length hsc; rw [spinonContent_length, hd] at h; omega
  have hm' : spinonMinusDiag p = ofRowLens wA hwA := by
    rw [spinonMinusDiag_def]; ext ⟨r, c⟩; simp [mem_ofRowLens, spinonMinusMomenta_def, hsc, hm]
  have hp' : spinonPlusDiag p = ofRowLens wB hwB := by
    rw [spinonPlusDiag_def]; ext ⟨r, c⟩; simp [mem_ofRowLens, spinonPlusMomenta_def, hsc, hp]
  rw [spinonEquiv_apply, spinonToPartition_def]; ext ⟨r, c⟩
  simp only [mem_cells, mem_ofDurfeeRectDecomp, mem_transpose, hd', hm', hp', mem_ofRowLens]
  dsimp only [Prod.swap]
  by_cases hrc : r < R ∧ c < C
  · simpa using hcheck ⟨r, hrc.1⟩ ⟨c, hrc.2⟩
  · refine ⟨fun h ↦ False.elim ?_, fun ⟨hr, _⟩ ↦ absurd ⟨by omega,
      by have := hBnd.2.2.2.2.2.2.2 r hr; omega⟩ hrc⟩
    rcases h with ⟨hr, hc⟩ | ⟨hc, hr, _⟩ | ⟨hr, hc, _⟩
    · omega
    · exact absurd ⟨by omega, by have := hBnd.2.2.2.1 r hr; omega⟩ hrc
    · exact absurd ⟨by have := hBnd.2.2.2.2.2.1 c hc; omega, by omega⟩ hrc
/-- Verification of spinon content, momenta, signs, energy formulas, and the spinon bijection
image on Example 3 (`encodePathAlt 0 μ` and `encodePathAlt 1 μ`, `μ = (15, 10, 6, 3, 2, 1, 1)`). -/
theorem witness_spinon_example :
    let μ := ofRowLensFin ![15, 10, 6, 3, 2, 1, 1] (Fin.antitone_iff_succ_le.mpr (by decide))
    let p₀ : PWeightSet 0 := ⟨encodePathAlt 0 μ, encodePathAlt_mem_PWeightSet 0 μ⟩
    let p₁ : PWeightSet 1 := ⟨encodePathAlt 1 μ, encodePathAlt_mem_PWeightSet 1 μ⟩
    spinonContent 0 (toWord p₀.1) =
      [(9, false), (7, true), (5, false), (4, true), (3, true), (1, false)] ∧
    spinonPlusMomenta 0 (toWord p₀.1) = [7, 4, 3] ∧
    spinonMinusMomenta 0 (toWord p₀.1) = [9, 5, 1] ∧
    spinonEquiv 0 p₀ = ofRowLens [12, 8, 4, 3, 3, 3, 2, 1, 1, 1] (by decide) ∧
    leftEnergy p₀.1 = 38 ∧ (spinonEquiv 0 p₀).card = 38 ∧
    spinonContent 1 (toWord p₁.1) =
      [(7, false), (5, false), (4, false), (3, true), (3, true), (2, true), (2, true)] ∧
    spinonPlusMomenta 1 (toWord p₁.1) = [3, 3, 2, 2] ∧
    spinonMinusMomenta 1 (toWord p₁.1) = [7, 5, 4] ∧
    spinonEquiv 1 p₁ = ofRowLens [11, 9, 8, 4, 4, 2] (by decide) ∧
    leftEnergy p₁.1 = 38 ∧ (spinonEquiv 1 p₁).card = 38 := by
  dsimp only
  set μ := ofRowLensFin ![15, 10, 6, 3, 2, 1, 1] (Fin.antitone_iff_succ_le.mpr (by decide))
  obtain ⟨hw0, hw1, he0, _, hr0, hr1⟩ := witness_example_lambda
  have hf0 : fStat 0 μ = 1 := by
    have h : repDim (encodePath 0 μ) = 3 := hr0
    simp only [repDim_encodePath, Fin.val_zero] at h; omega
  have hf1 : fStat 1 μ = 3 := by
    have h : repDim (encodePath 1 μ) = 8 := hr1
    simp only [repDim_encodePath, Fin.val_one] at h; omega
  have hfi0 := (kyotoCrystal 0).fIter_eq_some_iff.mpr (encodePath_eq_eIter_encodePathAlt 0 μ)
  have hfi1 := (kyotoCrystal 1).fIter_eq_some_iff.mpr (encodePath_eq_eIter_encodePathAlt 1 μ)
  have hstep {a : Fin 2} {x y : KyotoPath a} (h : (kyotoCrystal a).f sl2SimpleNode x = some y) :
      wordF1 (toWord x) = some (toWord y) := by rw [← kyotoCrystal_f_map_toWord, h, Option.map_some]
  let s₀ := [(9, false), (7, true), (5, false), (4, true), (3, true), (1, false)]
  let s₁ := [(7, false), (5, false), (4, false), (3, true), (3, true), (2, true), (2, true)]
  have hwa0 : encodeWordAlt 0 μ = spinonsToWord 0 s₀ := by
    rw [hf0, fIter_succ] at hfi0; obtain ⟨y, hy, hy'⟩ := Option.bind_eq_some_iff.mp hfi0
    rw [fIter_zero, Option.some.injEq] at hy'; subst hy'
    have h1 := hstep hy; rw [toWord_encodePath, hw0, toWord_encodePathAlt] at h1
    simp only [wordF1_cons_false, wordEps1_cons_false, wordEps1_cons_true, wordEps1_nil,
      Nat.reduceSub, Nat.reduceAdd, ↓reduceIte, Option.some.injEq] at h1; rw [← h1]; decide
  have hwa1 : encodeWordAlt 1 μ = spinonsToWord 1 s₁ := by
    rw [hf1, fIter_succ] at hfi1; obtain ⟨y1, hy1, h2⟩ := Option.bind_eq_some_iff.mp hfi1
    rw [fIter_succ] at h2; obtain ⟨y2, hy2, h3⟩ := Option.bind_eq_some_iff.mp h2
    rw [fIter_succ] at h3; obtain ⟨y3, hy3, h4⟩ := Option.bind_eq_some_iff.mp h3
    rw [fIter_zero, Option.some.injEq] at h4; subst h4
    have h1 := hstep hy1; have h2' := hstep hy2; have h3' := hstep hy3
    rw [toWord_encodePath, hw1] at h1; rw [toWord_encodePathAlt] at h3'
    let w₁ := [false, false, true, false, true, false, false, true, false, false, true, false,
      false, false, true, false, false, false, true, false, true]
    have hval : ((wordF1 w₁).bind wordF1).bind wordF1 = some (spinonsToWord 1 s₁) := by
      have h : ((wordF1 w₁).bind wordF1).bind wordF1 = some [true, false, true, false, true, true,
          false, true, true, false, true, false, false, false, true, false, false, false, true,
          false, true] := by simp [w₁, wordF1_cons_false, wordF1_cons_true]
      rw [h]; decide
    rw [h1, Option.bind_some, h2', Option.bind_some, h3', Option.some.injEq] at hval; exact hval
  have hsc0 : spinonContent 0 (toWord (encodePathAlt 0 μ)) = s₀ := by
    rw [toWord_encodePathAlt, hwa0]
    exact (spinonsToWord_props (N := 3) (by decide) (by simp [s₀, spinonOrder_def])).2
  have hsc1 : spinonContent 1 (toWord (encodePathAlt 1 μ)) = s₁ := by
    rw [toWord_encodePathAlt, hwa1]
    exact (spinonsToWord_props (N := 3) (by decide) (by simp [s₁, spinonOrder_def])).2
  have hcard : μ.card = 38 := by rw [← leftEnergy_encodePath 0 μ]; exact he0
  have hl0 : leftEnergy (encodePathAlt 0 μ) = 38 := by rw [leftEnergy_encodePathAlt, hcard]
  have hl1 : leftEnergy (encodePathAlt 1 μ) = 38 := by rw [leftEnergy_encodePathAlt, hcard]
  have heq0 : spinonEquiv 0 ⟨encodePathAlt 0 μ, encodePathAlt_mem_PWeightSet 0 μ⟩ =
      ofRowLens [12, 8, 4, 3, 3, 3, 2, 1, 1, 1] (by decide) :=
    spinonEquiv_eq_ofRowLens_of_content ⟨encodePathAlt 0 μ, encodePathAlt_mem_PWeightSet 0 μ⟩ 3 10
      12 (wA := [9, 5, 1]) (wB := [7, 4, 3]) (hwA := by decide) (hwB := by decide) hsc0
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have heq1 : spinonEquiv 1 ⟨encodePathAlt 1 μ, encodePathAlt_mem_PWeightSet 1 μ⟩ =
      ofRowLens [11, 9, 8, 4, 4, 2] (by decide) :=
    spinonEquiv_eq_ofRowLens_of_content ⟨encodePathAlt 1 μ, encodePathAlt_mem_PWeightSet 1 μ⟩ 3 6 11
      (wA := [7, 5, 4]) (wB := [3, 3, 2, 2]) (hwA := by decide) (hwB := by decide) hsc1
      (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨hsc0, by rw [spinonPlusMomenta_def, hsc0]; decide,
    by rw [spinonMinusMomenta_def, hsc0]; decide, heq0, hl0, by rw [card_spinonEquiv, hl0],
    hsc1, by rw [spinonPlusMomenta_def, hsc1]; decide,
    by rw [spinonMinusMomenta_def, hsc1]; decide, heq1, hl1, by rw [card_spinonEquiv, hl1]⟩

end Papers.arxiv_2605_30806
