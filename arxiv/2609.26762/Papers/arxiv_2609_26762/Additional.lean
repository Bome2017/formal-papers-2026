module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manjul Bhargava, "The existence and
   uniqueness of magic-faced hypercubes, and applications to Khajuraho most-perfect magic
   squares, cubes, and hypercubes", arXiv:2609.26762 (v2), https://arxiv.org/abs/2609.26762.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_26762.Coordinates
public import Papers.arxiv_2609_26762.GraphAut
public import Papers.arxiv_2609_26762.SubsetSums
import all Papers.arxiv_2609_26762.Defs
import all Papers.arxiv_2609_26762.GraphAut

/-!
# Additional Properties, Non-Normal Entries, and the $\mathbb{F}_{17}$ Counterexample

Formalization of Section 6 of Manjul Bhargava, *The existence and uniqueness of magic-faced
hypercubes, and applications to Khajuraho most-perfect magic squares, cubes, and hypercubes*
(`arXiv:2609.26762v2`), proved under standard Lean axioms: order-4/hypercube bridge,
pan-$r$-agonality (Theorem `thm:ragonal`), non-normal entry multisets (Theorem `thm:entries`,
Corollary `cor:entries` with counterexample and sharp repairs), and the $\mathbb{F}_{17}$
counterexample (Example `ex:f17` and Figure `fig:khajuraho_f17`).
-/

public section

namespace Papers.arxiv_2609_26762

open scoped BigOperators Papers.arxiv_2609_26762

/-! ### Part 1: Order-4 / Hypercube bridge over any `AddCommMonoid R` -/

private theorem sum_zmod4 {R : Type*} [AddCommMonoid R] (f : ZMod 4 → R) :
    ∑ t : ZMod 4, f t = f 0 + f 1 + f 2 + f 3 := by
  have hu : (Finset.univ : Finset (ZMod 4)).val = Multiset.ofList [0, 1, 2, 3] := by decide
  change ((Finset.univ : Finset (ZMod 4)).val.map f).sum = _; rw [hu]; simp [add_assoc]

private def pairBit {m : ℕ} (k : Fin m) (b : Fin 2) : Fin (2 * m) :=
  ⟨2 * k.1 + b.1, by have := b.isLt; omega⟩

private theorem pairBit_div {m : ℕ} (k : Fin m) (b : Fin 2) : (pairBit k b).1 / 2 = k.1 := by
  have := b.isLt; simp [pairBit]; omega

private theorem pairBit_mod {m : ℕ} (k : Fin m) (b : Fin 2) : (pairBit k b).1 % 2 = b.1 := by
  have := b.isLt; simp [pairBit]; omega

private def pairBitEquiv (m : ℕ) : Fin m × Fin 2 ≃ Fin (2 * m) where
  toFun p := pairBit p.1 p.2
  invFun idx := (⟨idx.1 / 2, by omega⟩, ⟨idx.1 % 2, Nat.mod_lt _ (by omega)⟩)
  left_inv := fun ⟨k, b⟩ ↦ by ext <;> [exact pairBit_div k b; exact pairBit_mod k b]
  right_inv idx := Fin.ext (by simp [pairBit]; omega)

private theorem torusToHypercubeIso_pairBit {m : ℕ} (p : Fin m → ZMod 4) (k : Fin m) (b : Fin 2) :
    torusToHypercubeIso m p (pairBit k b) = grayCode (p k) b := by
  rw [torusToHypercubeIso_apply]
  congr 1; · congr 1; exact Fin.ext (pairBit_div k b)
  · exact Fin.ext (pairBit_mod k b)

private theorem grayCode_exists_flip_add_one (z : ZMod 4) :
    ∃ b : Fin 2, grayCode (z + 1) = flipBit b (grayCode z) :=
  hypercubeGraph_adj_iff_flipBit.mp <| grayCode_adj_iff.mp (Or.inr (by ring))

private theorem grayCode_flipBit_step (z : ZMod 4) (b : Fin 2) :
    ∃ w : ZMod 4, (w = z ∨ w + 1 = z) ∧ flipBit b (grayCode w) = grayCode (w + 1) := by
  have h : ∀ z : ZMod 4, ∀ b : Fin 2,
      (flipBit b (grayCode z) = grayCode (z + 1)) ∨
      (flipBit b (grayCode (z - 1)) = grayCode ((z - 1) + 1)) := by decide
  rcases h z b with h1 | h2
  · exact ⟨z, Or.inl rfl, h1⟩
  · exact ⟨z - 1, Or.inr (sub_add_cancel z 1), h2⟩

private theorem torusToHypercubeIso_update_eq_flipBit {m : ℕ} (p : Fin m → ZMod 4) (k : Fin m)
    (t : ZMod 4) (b : Fin 2) (ht : grayCode t = flipBit b (grayCode (p k))) :
    torusToHypercubeIso m (Function.update p k t) =
      flipBit (pairBit k b) (torusToHypercubeIso m p) := by
  funext idx
  by_cases h : idx = pairBit k b
  · subst h; rw [torusToHypercubeIso_pairBit, Function.update_self, ht, flipBit_apply_same,
      flipBit_apply_same, torusToHypercubeIso_pairBit]
  · rw [flipBit_apply_ne h, torusToHypercubeIso_apply, torusToHypercubeIso_apply]
    by_cases hk : (⟨idx.1 / 2, by omega⟩ : Fin m) = k
    · have hbne : (⟨idx.1 % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2) ≠ b := fun hb ↦ h <| Fin.ext <| by
        have h1 : idx.1 / 2 = k.1 := congrArg Fin.val hk
        have h2 : idx.1 % 2 = b.1 := congrArg Fin.val hb; simp [pairBit]; omega
      rw [hk, Function.update_self, ht, flipBit_apply_ne hbne]
    · rw [Function.update_of_ne hk]

private def flip0ZMod (w : ZMod 4) : ZMod 4 := if w = 0 ∨ w = 2 then w + 1 else w - 1
private def flip1ZMod (w : ZMod 4) : ZMod 4 := if w = 0 ∨ w = 2 then w - 1 else w + 1

private theorem sum_zmod4_eq_face {m : ℕ} {R : Type*} [AddCommMonoid R]
    (A : (Fin (2 * m) → Bool) → R) (p : Fin m → ZMod 4) (k : Fin m) :
    ∑ t : ZMod 4, A (torusToHypercubeIso m (Function.update p k t)) =
      let x := torusToHypercubeIso m p
      A x + A (flipBit (pairBit k 0) x) + A (flipBit (pairBit k 1) x) +
        A (flipBit (pairBit k 0) (flipBit (pairBit k 1) x)) := by
  dsimp only
  have hfl : ∀ w : ZMod 4,
      flipBit 0 (grayCode w) = grayCode (flip0ZMod w) ∧
      flipBit 1 (grayCode w) = grayCode (flip1ZMod w) ∧
      flipBit 0 (flipBit 1 (grayCode w)) = grayCode (w + 2) := by decide
  obtain ⟨h0, h1, h01⟩ := hfl (p k)
  have hu0 := torusToHypercubeIso_update_eq_flipBit p k (flip0ZMod (p k)) 0 h0.symm
  have hu1 := torusToHypercubeIso_update_eq_flipBit p k (flip1ZMod (p k)) 1 h1.symm
  have hu2 : torusToHypercubeIso m (Function.update p k (p k + 2)) =
      flipBit (pairBit k 0) (flipBit (pairBit k 1) (torusToHypercubeIso m p)) := by
    have hstep := torusToHypercubeIso_update_eq_flipBit (Function.update p k (flip1ZMod (p k)))
      k (p k + 2) 0 (by rw [Function.update_self, ← h1, ← h01])
    rwa [Function.update_idem, hu1] at hstep
  have hself : A (torusToHypercubeIso m p) =
      A (torusToHypercubeIso m (Function.update p k (p k))) := by rw [Function.update_eq_self]
  rw [sum_zmod4, ← hu2, ← hu0, ← hu1, hself]
  have hcases : ∀ w : ZMod 4,
      (w = 0 ∧ flip0ZMod w = 1 ∧ flip1ZMod w = 3 ∧ w + 2 = 2) ∨
      (w = 1 ∧ flip0ZMod w = 0 ∧ flip1ZMod w = 2 ∧ w + 2 = 3) ∨
      (w = 2 ∧ flip0ZMod w = 3 ∧ flip1ZMod w = 1 ∧ w + 2 = 0) ∨
      (w = 3 ∧ flip0ZMod w = 2 ∧ flip1ZMod w = 0 ∧ w + 2 = 1) := by decide
  rcases hcases (p k) with ⟨h, h0', h1', h2'⟩ | ⟨h, h0', h1', h2'⟩ |
      ⟨h, h0', h1', h2'⟩ | ⟨h, h0', h1', h2'⟩ <;> (rw [h0', h1', h2', h]; ac_rfl)

/-- Under the Gray code isomorphism `torusToHypercubeIso m`, compactness of an order-4 hypercube
over any `AddCommMonoid R` is equivalent to face-magicness of the corresponding `2m`-cube. -/
theorem isOrder4CompactWith_iff_isFaceMagicWith {m : ℕ} {R : Type*} [AddCommMonoid R]
    (A : (Fin (2 * m) → Bool) → R) (C : R) :
    IsOrder4CompactWith (A ∘ torusToHypercubeIso m) C ↔ IsFaceMagicWith A C := by
  rw [isOrder4CompactWith_iff, isOrder4MagicWith_iff, isOrder4SubsquareWith_iff,
    isFaceMagicWith_iff]
  constructor
  · rintro ⟨hmag, hsub⟩ x i j hij
    let p : Fin m → ZMod 4 := (torusToHypercubeIso m).symm x
    have hx : torusToHypercubeIso m p = x := (torusToHypercubeIso m).apply_symm_apply x
    let k₁ : Fin m := ⟨i.1 / 2, by omega⟩; let k₂ : Fin m := ⟨j.1 / 2, by omega⟩
    let b₁ : Fin 2 := ⟨i.1 % 2, Nat.mod_lt _ (by omega)⟩
    let b₂ : Fin 2 := ⟨j.1 % 2, Nat.mod_lt _ (by omega)⟩
    have hi_eq : i = pairBit k₁ b₁ := Fin.ext (by simp [pairBit, k₁, b₁]; omega)
    have hj_eq : j = pairBit k₂ b₂ := Fin.ext (by simp [pairBit, k₂, b₂]; omega)
    by_cases hk : k₁ = k₂
    · have hline := hmag p k₁
      simp only [Function.comp_apply, sum_zmod4_eq_face, hx] at hline
      have hb_ne : b₁ ≠ b₂ := fun h ↦ hij (by rw [hi_eq, hj_eq, hk, h])
      rcases (show b₁ = 0 ∨ b₁ = 1 by have := b₁.isLt; omega) with hb1 | hb1 <;>
        rcases (show b₂ = 0 ∨ b₂ = 1 by have := b₂.isLt; omega) with hb2 | hb2
      · exact absurd (hb1.trans hb2.symm) hb_ne
      · rwa [hi_eq, hj_eq, ← hk, hb1, hb2]
      · rw [hi_eq, hj_eq, ← hk, hb1, hb2, flipBit_comm (pairBit k₁ 1), ← hline]; ac_rfl
      · exact absurd (hb1.trans hb2.symm) hb_ne
    · obtain ⟨z₁, hz1, hstep1⟩ := grayCode_flipBit_step (p k₁) b₁
      obtain ⟨z₂, hz2, hstep2⟩ := grayCode_flipBit_step (p k₂) b₂
      let q : Fin m → ZMod 4 := Function.update (Function.update p k₁ z₁) k₂ z₂
      have hq1 : q k₁ = z₁ := by simp [q, hk]
      have hq2 : q k₂ = z₂ := by simp [q]
      have hsq := hsub q k₁ k₂ hk; simp only [Function.comp_apply] at hsq
      have hq_k1 : torusToHypercubeIso m (Function.update q k₁ (q k₁ + 1)) =
          flipBit i (torusToHypercubeIso m q) :=
        hi_eq ▸ torusToHypercubeIso_update_eq_flipBit q k₁ _ b₁ (by rw [hq1, ← hstep1])
      have hq_k2 : torusToHypercubeIso m (Function.update q k₂ (q k₂ + 1)) =
          flipBit j (torusToHypercubeIso m q) :=
        hj_eq ▸ torusToHypercubeIso_update_eq_flipBit q k₂ _ b₂ (by rw [hq2, ← hstep2])
      have hq_k12 :
          torusToHypercubeIso m (Function.update (Function.update q k₁ (q k₁ + 1)) k₂ (q k₂ + 1)) =
            flipBit i (flipBit j (torusToHypercubeIso m q)) := by
        rw [hj_eq, flipBit_comm i (pairBit k₂ b₂), ← hq_k1]
        exact torusToHypercubeIso_update_eq_flipBit _ k₂ _ b₂
          (by rw [Function.update_of_ne (Ne.symm hk), hq2, ← hstep2])
      rw [hq_k1, hq_k2, hq_k12] at hsq; set y := torusToHypercubeIso m q
      have hq_eq : ∀ r : Fin m → ZMod 4, r k₁ = p k₁ → r k₂ = p k₂ →
          (∀ k, k ≠ k₁ → k ≠ k₂ → r k = p k) → r = p := fun r h1 h2 ho ↦ funext fun k ↦ by
        by_cases hk1 : k = k₁; · exact hk1 ▸ h1
        by_cases hk2 : k = k₂; · exact hk2 ▸ h2
        exact ho k hk1 hk2
      have hmem : x = y ∨ x = flipBit i y ∨ x = flipBit j y ∨ x = flipBit i (flipBit j y) := by
        rcases hz1 with hz1 | hz1 <;> rcases hz2 with hz2 | hz2
        · left; rw [← hx]; exact congrArg _ (hq_eq q (by simp [q, hk, hz1]) (by simp [q, hz2])
            (fun k h1 h2 ↦ by simp [q, h1, h2])).symm
        · right; right; left; rw [← hx, ← hq_k2]
          exact congrArg _ (hq_eq _ (by simp [q, hk, hz1]) (by simp [q, hz2])
            (fun k h1 h2 ↦ by simp [q, h1, h2])).symm
        · right; left; rw [← hx, ← hq_k1]
          exact congrArg _ (hq_eq _ (by simp [q, hk, hz1]) (by simp [q, Ne.symm hk, hz2])
            (fun k h1 h2 ↦ by simp [q, h1, h2])).symm
        · right; right; right; rw [← hx, ← hq_k12]
          exact congrArg _ (hq_eq _ (by simp [q, hk, hz1]) (by simp [q, hz2])
            (fun k h1 h2 ↦ by simp [q, h1, h2])).symm
      rcases hmem with hx' | hx' | hx' | hx'
      · rw [hx']; exact hsq
      · rw [hx', flipBit_flipBit, flipBit_comm j i, flipBit_flipBit, ← hsq]; ac_rfl
      · rw [hx', flipBit_flipBit, ← hsq]; ac_rfl
      · rw [hx', flipBit_flipBit, flipBit_comm j i, flipBit_flipBit, flipBit_flipBit, ← hsq]; ac_rfl
  · intro hA
    refine ⟨fun p k ↦ ?_, fun p k₁ k₂ hk ↦ ?_⟩
    · simp only [Function.comp_apply, sum_zmod4_eq_face]
      exact hA _ (pairBit k 0) (pairBit k 1)
        (fun h ↦ by have := congrArg Fin.val h; simp [pairBit] at this)
    · simp only [Function.comp_apply]
      obtain ⟨b₁, hb1⟩ := grayCode_exists_flip_add_one (p k₁)
      obtain ⟨b₂, hb2⟩ := grayCode_exists_flip_add_one (p k₂)
      have hne : pairBit k₁ b₁ ≠ pairBit k₂ b₂ := fun h ↦ hk <| Fin.ext <| by
        have := congrArg Fin.val h
        have h1 := b₁.isLt; have h2 := b₂.isLt; simp [pairBit] at this; omega
      have h1 := torusToHypercubeIso_update_eq_flipBit p k₁ (p k₁ + 1) b₁ hb1
      have h2 := torusToHypercubeIso_update_eq_flipBit p k₂ (p k₂ + 1) b₂ hb2
      have h12 := torusToHypercubeIso_update_eq_flipBit (Function.update p k₁ (p k₁ + 1))
        k₂ (p k₂ + 1) b₂ (by rw [Function.update_of_ne (Ne.symm hk)]; exact hb2)
      rw [h12, h1, h2, flipBit_comm (pairBit k₂ b₂)]
      exact hA (torusToHypercubeIso m p) (pairBit k₁ b₁) (pairBit k₂ b₂) hne

/-- Under `torusToHypercubeIso m`, completeness of an order-4 hypercube over `R` is equivalent
to associativity of the corresponding `2m`-dimensional hypercube. -/
theorem isOrder4CompleteWith_iff_isAssociativeWith {m : ℕ} {R : Type*} [AddCommMonoid R]
    (A : (Fin (2 * m) → Bool) → R) (D : R) :
    IsOrder4CompleteWith (A ∘ torusToHypercubeIso m) D ↔ IsAssociativeWith A D := by
  rw [isOrder4CompleteWith_iff, isAssociativeWith_iff]
  exact ⟨fun h x ↦ by
      simpa [Function.comp_apply, torusToHypercubeIso_add_two] using
        h ((torusToHypercubeIso m).symm x),
    fun h p ↦ by simp only [Function.comp_apply, torusToHypercubeIso_add_two]; exact h _⟩

/-- Every complete order-4 hypercube with pair sum `D` is automatically pandiagonal with magic
constant `D + D`. -/
theorem isOrder4Complete_implies_pandiagonal {m : ℕ} {R : Type*} [AddCommMonoid R]
    {M : (Fin m → ZMod 4) → R} {D : R} (h : IsOrder4CompleteWith M D) :
    IsOrder4PandiagonalWith M (D + D) := by
  rw [isOrder4CompleteWith_iff] at h; rw [isOrder4PandiagonalWith_iff]
  intro p v hv
  have hz2 : ∀ b : ZMod 4, b = 1 ∨ b = 3 → (2 : ZMod 4) * b = 2 := by decide
  have hz3 : ∀ a b : ZMod 4, b = 1 ∨ b = 3 → a + 3 * b = a + 1 * b + 2 := by decide
  have h2v : (2 : ZMod 4) • v = fun _ ↦ 2 := funext fun k ↦ hz2 (v k) (hv k)
  have h3 : p + (3 : ZMod 4) • v = (p + (1 : ZMod 4) • v) + fun _ ↦ 2 := funext fun k ↦
    hz3 (p k) (v k) (hv k)
  rw [sum_zmod4, zero_smul, add_zero, h2v, h3]
  calc _ = (M p + M (p + fun _ ↦ 2)) +
            (M (p + (1 : ZMod 4) • v) + M (p + (1 : ZMod 4) • v + fun _ ↦ 2)) := by ac_rfl
    _ = D + D := by rw [h p, h (p + (1 : ZMod 4) • v)]

/-- Under `torusToHypercubeIso m`, most-perfection of an order-4 hypercube over `R` is equivalent
to face-magicness together with associativity (with antipodal sum half the magic constant). -/
theorem isOrder4MostPerfectWith_iff_isFaceMagicWith_and_isAssociativeWith
    {m : ℕ} {R : Type*} [AddCommMonoid R] (A : (Fin (2 * m) → Bool) → R) (C : R) :
    IsOrder4MostPerfectWith (A ∘ torusToHypercubeIso m) C ↔
      IsFaceMagicWith A C ∧ ∃ D, D + D = C ∧ IsAssociativeWith A D := by
  rw [isOrder4MostPerfectWith_iff, isOrder4CompactWith_iff_isFaceMagicWith]
  exact ⟨fun ⟨hfm, _, D, hDC, hcomp⟩ ↦
      ⟨hfm, D, hDC, (isOrder4CompleteWith_iff_isAssociativeWith A D).mp hcomp⟩,
    fun ⟨hfm, D, hDC, hassoc⟩ ↦
      let hcomp := (isOrder4CompleteWith_iff_isAssociativeWith A D).mpr hassoc
      ⟨hfm, hDC ▸ isOrder4Complete_implies_pandiagonal hcomp, D, hDC, hcomp⟩⟩

/-! ### Part 2: Pan-$r$-agonality (Theorem `thm:ragonal`) -/

private def movingBits {m : ℕ} (I : Finset (Fin m)) : Finset (Fin (2 * m)) :=
  Finset.univ.filter fun idx ↦ (⟨idx.1 / 2, by omega⟩ : Fin m) ∈ I

private def grayWeight (z : ZMod 4) : ℕ :=
  (if grayCode z 0 then 1 else 0) + (if grayCode z 1 then 1 else 0)

private theorem card_vertexSupport_torusToHypercubeIso {m : ℕ} (q : Fin m → ZMod 4) :
    (vertexSupport (torusToHypercubeIso m q)).card = ∑ k : Fin m, grayWeight (q k) := by
  have h1 : (vertexSupport (torusToHypercubeIso m q)).card =
      ∑ idx : Fin (2 * m), if torusToHypercubeIso m q idx = true then 1 else 0 := by
    rw [Finset.sum_boole, Nat.cast_id]; rfl
  rw [h1, ← Equiv.sum_comp (pairBitEquiv m), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Fin.sum_univ_two]; simp only [pairBitEquiv, Equiv.coe_fn_mk, torusToHypercubeIso_pairBit,
    grayWeight]

private theorem grayWeight_add_step_mod2 (z v : ZMod 4) (hv : v = 1 ∨ v = 3) :
    ((grayWeight (z + v) : ZMod 2) = (grayWeight z : ZMod 2) + 1) ∧
    ((grayWeight (z + 2 * v) : ZMod 2) = (grayWeight z : ZMod 2)) ∧
    ((grayWeight (z + 3 * v) : ZMod 2) = (grayWeight z : ZMod 2) + 1) := by
  rcases hv with rfl | rfl <;> fin_cases z <;> decide

private theorem panRAgonal_parities {m : ℕ} (p : Fin m → ZMod 4) (I : Finset (Fin m))
    (v : Fin m → ZMod 4) (hvI : ∀ k ∈ I, v k = 1 ∨ v k = 3) (hvNot : ∀ k ∉ I, v k = 0) :
    (Even (vertexSupport (torusToHypercubeIso m (p + (2 : ZMod 4) • v))).card ↔
      Even (vertexSupport (torusToHypercubeIso m p)).card) ∧
    (Even (vertexSupport (torusToHypercubeIso m (p + (1 : ZMod 4) • v))).card ↔
      (Even (vertexSupport (torusToHypercubeIso m p)).card ↔ Even I.card)) ∧
    (Even (vertexSupport (torusToHypercubeIso m (p + (3 : ZMod 4) • v))).card ↔
      (Even (vertexSupport (torusToHypercubeIso m p)).card ↔ Even I.card)) := by
  have hev : ∀ n : ℕ, Even n ↔ (n : ZMod 2) = 0 := fun n ↦
    (ZMod.natCast_eq_zero_iff_even (n := n)).symm
  have hcast : ∀ q : Fin m → ZMod 4, ((vertexSupport (torusToHypercubeIso m q)).card : ZMod 2) =
      ∑ k : Fin m, (grayWeight (q k) : ZMod 2) := fun q ↦ by
    rw [card_vertexSupport_torusToHypercubeIso, Nat.cast_sum]
  have h13 : ∀ t : ZMod 4, t = 1 ∨ t = 3 →
      ((vertexSupport (torusToHypercubeIso m (p + t • v))).card : ZMod 2) =
        ((vertexSupport (torusToHypercubeIso m p)).card : ZMod 2) + (I.card : ZMod 2) := by
    intro t ht
    rw [hcast, hcast]
    have hpt : ∀ k : Fin m, (grayWeight ((p + t • v) k) : ZMod 2) =
        (grayWeight (p k) : ZMod 2) + if k ∈ I then 1 else 0 := fun k ↦ by
      by_cases hk : k ∈ I
      · simp only [hk, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rcases ht with rfl | rfl
        · rw [one_mul]; exact (grayWeight_add_step_mod2 (p k) (v k) (hvI k hk)).1
        · exact (grayWeight_add_step_mod2 (p k) (v k) (hvI k hk)).2.2
      · simp [hk, hvNot k hk]
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul, mul_one]
  have h2 : ((vertexSupport (torusToHypercubeIso m (p + (2 : ZMod 4) • v))).card : ZMod 2) =
      ((vertexSupport (torusToHypercubeIso m p)).card : ZMod 2) := by
    rw [hcast, hcast]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : k ∈ I
    · exact (grayWeight_add_step_mod2 (p k) (v k) (hvI k hk)).2.1
    · simp [hvNot k hk]
  have hz2 : ∀ a b : ZMod 2, a + b = 0 ↔ (a = 0 ↔ b = 0) := by decide
  exact ⟨by rw [hev, hev, h2], by rw [hev, hev, hev, h13 1 (Or.inl rfl), hz2],
    by rw [hev, hev, hev, h13 3 (Or.inr rfl), hz2]⟩

private theorem sum_split_pair {α R : Type*} [DecidableEq α] [AddCommMonoid R]
    (S₁ S₂ T : Finset α) (f : α → R) (hdisj : Disjoint (S₁ ∩ T) (S₂ ∩ T))
    (hun : S₁ ∩ T ∪ S₂ ∩ T = T) (hsd : S₁ \ T = S₂ \ T) :
    ∑ i ∈ S₁, f i + ∑ i ∈ S₂, f i =
      ∑ i ∈ T, f i + (∑ i ∈ S₁ \ T, f i + ∑ i ∈ S₁ \ T, f i) := by
  have split : ∀ S : Finset α, ∑ i ∈ S, f i = ∑ i ∈ S ∩ T, f i + ∑ i ∈ S \ T, f i := fun S ↦ by
    rw [← Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦
      (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2)]
    congr 1; ext i; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  calc ∑ i ∈ S₁, f i + ∑ i ∈ S₂, f i
      = (∑ i ∈ S₁ ∩ T, f i + ∑ i ∈ S₂ ∩ T, f i) +
          (∑ i ∈ S₁ \ T, f i + ∑ i ∈ S₁ \ T, f i) := by rw [split S₁, split S₂, hsd]; ac_rfl
    _ = ∑ i ∈ T, f i + (∑ i ∈ S₁ \ T, f i + ∑ i ∈ S₁ \ T, f i) := by
          rw [← Finset.sum_union hdisj, hun]

private theorem two_mul_add_two_mul {R : Type*} [Semiring R] (x : R) :
    2 * x + 2 * x = 4 * x := by
  have h4 : (4 : R) = ((2 + 2 : ℕ) : R) := rfl
  rw [h4, Nat.cast_add, add_mul]
  rfl

private theorem coordHypercube_flip_subset_pair {n : ℕ} {R : Type*} [Semiring R]
    (a₀ : R) (b : Fin (n + 1) → R) (T : Finset (Fin n)) (x y : Fin n → Bool)
    (hT : ∀ i ∈ T, y i = !x i) (hTc : ∀ i ∉ T, y i = x i)
    (hpar : Even (vertexSupport y).card ↔ Even (vertexSupport x).card) :
    coordHypercube a₀ b x + coordHypercube a₀ b y =
      if Even (vertexSupport x).card then
        2 * a₀ + ∑ i ∈ T, b i.succ + 2 * ∑ i ∈ vertexSupport x \ T, b i.succ
      else
        2 * a₀ + 2 * b 0 + ∑ i ∈ T, b i.succ +
          2 * ∑ i ∈ Tᶜ \ (vertexSupport x \ T), b i.succ := by
  by_cases hx : Even (vertexSupport x).card
  · simp only [hx, ↓reduceIte]
    rw [coordHypercube_apply_even _ _ hx, coordHypercube_apply_even _ _ (hpar.mpr hx)]
    have hsp := sum_split_pair (vertexSupport x) (vertexSupport y) T (fun i ↦ b i.succ)
      (Finset.disjoint_left.mpr fun i h1 h2 ↦ by
        simp only [Finset.mem_inter, mem_vertexSupport] at h1 h2
        rw [hT i h1.2, h1.1] at h2; simp at h2)
      (by ext i; simp only [Finset.mem_union, Finset.mem_inter, mem_vertexSupport]
          refine ⟨fun h ↦ h.elim And.right And.right, fun hi ↦ ?_⟩
          cases hxi : x i
          · exact Or.inr ⟨by rw [hT i hi, hxi]; rfl, hi⟩
          · exact Or.inl ⟨rfl, hi⟩)
      (by ext i; simp only [Finset.mem_sdiff, mem_vertexSupport]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by rwa [hTc i h2], h2⟩, fun ⟨h1, h2⟩ ↦ ⟨by rwa [← hTc i h2], h2⟩⟩)
    calc _ = 2 * a₀ + (∑ i ∈ vertexSupport x, b i.succ + ∑ i ∈ vertexSupport y, b i.succ) := by
              rw [two_mul a₀]; ac_rfl
      _ = _ := by rw [hsp, two_mul (∑ i ∈ vertexSupport x \ T, b i.succ)]; ac_rfl
  · simp only [hx, ↓reduceIte]
    rw [coordHypercube_apply_odd _ _ hx, coordHypercube_apply_odd _ _ (fun h ↦ hx (hpar.mp h))]
    have hsdiff_x : (vertexSupport x)ᶜ \ T = Tᶜ \ (vertexSupport x \ T) := by
      ext i; simp only [Finset.mem_sdiff, Finset.mem_compl]; tauto
    have hsp := sum_split_pair (vertexSupport x)ᶜ (vertexSupport y)ᶜ T (fun i ↦ b i.succ)
      (Finset.disjoint_left.mpr fun i h1 h2 ↦ by
        simp only [Finset.mem_inter, Finset.mem_compl, mem_vertexSupport] at h1 h2
        rw [hT i h1.2, Bool.eq_false_iff.mpr h1.1] at h2; simp at h2)
      (by ext i; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl, mem_vertexSupport]
          refine ⟨fun h ↦ h.elim And.right And.right, fun hi ↦ ?_⟩
          cases hxi : x i
          · exact Or.inl ⟨by simp, hi⟩
          · exact Or.inr ⟨by rw [hT i hi, hxi]; simp, hi⟩)
      (by ext i; simp only [Finset.mem_sdiff, Finset.mem_compl, mem_vertexSupport]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun h3 ↦ h1 (by rwa [← hTc i h2]), h2⟩,
            fun ⟨h1, h2⟩ ↦ ⟨fun h3 ↦ h1 (by rwa [hTc i h2]), h2⟩⟩)
    calc _ = 2 * a₀ + 2 * b 0 +
              (∑ i ∈ (vertexSupport x)ᶜ, b i.succ + ∑ i ∈ (vertexSupport y)ᶜ, b i.succ) := by
              rw [two_mul a₀, two_mul (b 0)]; ac_rfl
      _ = _ := by
          rw [hsp, hsdiff_x, two_mul (∑ i ∈ Tᶜ \ (vertexSupport x \ T), b i.succ)]; ac_rfl

private theorem coordHypercube_panRAgonal_split {m : ℕ} {R : Type*} [Semiring R]
    (a₀ : R) (b : Fin (2 * m + 1) → R) (p : Fin m → ZMod 4) (I : Finset (Fin m))
    (v : Fin m → ZMod 4) (hvI : ∀ k ∈ I, v k = 1 ∨ v k = 3) (hvNot : ∀ k ∉ I, v k = 0) :
    let T := movingBits I; let x₀ := torusToHypercubeIso m p
    let x₁ := torusToHypercubeIso m (p + (1 : ZMod 4) • v); let U := vertexSupport x₀ \ T
    ∑ t : ZMod 4, coordHypercube a₀ b (torusToHypercubeIso m (p + t • v)) =
      (if Even (vertexSupport x₀).card then 2 * a₀ + ∑ i ∈ T, b i.succ + 2 * ∑ i ∈ U, b i.succ
       else 2 * a₀ + 2 * b 0 + ∑ i ∈ T, b i.succ + 2 * ∑ i ∈ Tᶜ \ U, b i.succ) +
      (if Even (vertexSupport x₁).card then 2 * a₀ + ∑ i ∈ T, b i.succ + 2 * ∑ i ∈ U, b i.succ
       else 2 * a₀ + 2 * b 0 + ∑ i ∈ T, b i.succ + 2 * ∑ i ∈ Tᶜ \ U, b i.succ) := by
  dsimp only
  have hshift2 : ∀ (q : Fin m → ZMod 4) (idx : Fin (2 * m)),
      torusToHypercubeIso m (q + (2 : ZMod 4) • v) idx =
        if idx ∈ movingBits I then !(torusToHypercubeIso m q idx)
        else torusToHypercubeIso m q idx := fun q idx ↦ by
    rw [torusToHypercubeIso_apply, torusToHypercubeIso_apply]
    simp only [movingBits, Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    split_ifs with h
    · rw [show (2 : ZMod 4) * v ⟨idx.1 / 2, by omega⟩ = 2 by
        rcases hvI _ h with hv | hv <;> rw [hv] <;> decide, grayCode_add_two]
    · rw [hvNot _ h, mul_zero, add_zero]
  have h3_eq : p + (3 : ZMod 4) • v = (p + (1 : ZMod 4) • v) + (2 : ZMod 4) • v := funext fun k ↦ by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hsdiff : vertexSupport (torusToHypercubeIso m (p + (1 : ZMod 4) • v)) \ movingBits I =
      vertexSupport (torusToHypercubeIso m p) \ movingBits I := by
    ext i; simp only [Finset.mem_sdiff, mem_vertexSupport, movingBits, Finset.mem_filter,
      Finset.mem_univ, true_and]
    refine and_congr_left fun hnot ↦ ?_
    rw [torusToHypercubeIso_apply, torusToHypercubeIso_apply]; simp [hvNot _ hnot]
  obtain ⟨hp2, hp1, hp3⟩ := panRAgonal_parities p I v hvI hvNot
  have hpair02 := coordHypercube_flip_subset_pair a₀ b (movingBits I)
    (torusToHypercubeIso m p) (torusToHypercubeIso m (p + (2 : ZMod 4) • v))
    (fun i hi ↦ by simpa [hi] using hshift2 p i) (fun i hi ↦ by simpa [hi] using hshift2 p i) hp2
  have hpair13 := coordHypercube_flip_subset_pair a₀ b (movingBits I)
    (torusToHypercubeIso m (p + (1 : ZMod 4) • v)) (torusToHypercubeIso m (p + (3 : ZMod 4) • v))
    (fun i hi ↦ by rw [h3_eq]; simpa [hi] using hshift2 (p + (1 : ZMod 4) • v) i)
    (fun i hi ↦ by rw [h3_eq]; simpa [hi] using hshift2 (p + (1 : ZMod 4) • v) i)
    (by rw [hp3, hp1])
  rw [hsdiff] at hpair13
  rw [sum_zmod4, zero_smul, add_zero,
    show ∀ w x y z : R, w + x + y + z = (w + y) + (x + z) from fun _ _ _ _ ↦ by ac_rfl,
    hpair02, hpair13]

/-- General coordinate sum formula for odd-$r$ pan-$r$-agonals of `coordHypercube a₀ b`:
every odd-$r$ pan-$r$-agonal sums to `4 * a₀ + 2 * ∑ k, b k`. -/
theorem coordHypercube_panRAgonal_sum_odd {m r : ℕ} {R : Type*} [Semiring R]
    (a₀ : R) (b : Fin (2 * m + 1) → R) (p : Fin m → ZMod 4) (I : Finset (Fin m))
    (v : Fin m → ZMod 4) (hcard : I.card = r) (hodd : Odd r)
    (hvI : ∀ k ∈ I, v k = 1 ∨ v k = 3) (hvNot : ∀ k ∉ I, v k = 0) :
    ∑ t : ZMod 4, coordHypercube a₀ b (torusToHypercubeIso m (p + t • v)) =
      4 * a₀ + 2 * ∑ k : Fin (2 * m + 1), b k := by
  rw [coordHypercube_panRAgonal_split a₀ b p I v hvI hvNot, Fin.sum_univ_succ]
  have hp1 := (panRAgonal_parities p I v hvI hvNot).2.1
  have hnotEvI : ¬ Even I.card := hcard ▸ Nat.not_even_iff_odd.mpr hodd
  have hU_compl : ∑ i ∈ vertexSupport (torusToHypercubeIso m p) \ movingBits I, b i.succ +
      ∑ i ∈ (movingBits I)ᶜ \ (vertexSupport (torusToHypercubeIso m p) \ movingBits I), b i.succ =
        ∑ i ∈ (movingBits I)ᶜ, b i.succ := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset
      (fun i hi ↦ Finset.mem_compl.mpr (Finset.mem_sdiff.mp hi).2)]
  have hclose : (2 * a₀ + ∑ i ∈ movingBits I, b i.succ +
      2 * ∑ i ∈ vertexSupport (torusToHypercubeIso m p) \ movingBits I, b i.succ) +
      (2 * a₀ + 2 * b 0 + ∑ i ∈ movingBits I, b i.succ +
        2 * ∑ i ∈ (movingBits I)ᶜ \
          (vertexSupport (torusToHypercubeIso m p) \ movingBits I), b i.succ) =
      4 * a₀ + 2 * (b 0 + ∑ i : Fin (2 * m), b i.succ) := by
    calc _ = (2 * a₀ + 2 * a₀) + 2 * b 0 +
              ((∑ i ∈ movingBits I, b i.succ + ∑ i ∈ movingBits I, b i.succ) +
                (2 * ∑ i ∈ vertexSupport (torusToHypercubeIso m p) \ movingBits I, b i.succ +
                  2 * ∑ i ∈ (movingBits I)ᶜ \
                    (vertexSupport (torusToHypercubeIso m p) \ movingBits I), b i.succ)) := by
              ac_rfl
      _ = 4 * a₀ + 2 * b 0 +
            2 * (∑ i ∈ movingBits I, b i.succ +
              (∑ i ∈ vertexSupport (torusToHypercubeIso m p) \ movingBits I, b i.succ +
                ∑ i ∈ (movingBits I)ᶜ \
                  (vertexSupport (torusToHypercubeIso m p) \ movingBits I), b i.succ)) := by
            rw [two_mul_add_two_mul, ← two_mul (∑ i ∈ movingBits I, b i.succ),
              ← mul_add, ← mul_add]
      _ = 4 * a₀ + 2 * (b 0 + ∑ i : Fin (2 * m), b i.succ) := by
            rw [hU_compl, Finset.sum_add_sum_compl, mul_add]; ac_rfl
  by_cases hx0 : Even (vertexSupport (torusToHypercubeIso m p)).card
  · have hx1 : ¬ Even (vertexSupport (torusToHypercubeIso m (p + (1 : ZMod 4) • v))).card :=
      fun h ↦ hnotEvI ((hp1.mp h).mp hx0)
    simp only [hx0, hx1, ↓reduceIte]; exact hclose
  · have hx1 : Even (vertexSupport (torusToHypercubeIso m (p + (1 : ZMod 4) • v))).card :=
      hp1.mpr ⟨fun h ↦ absurd h hx0, fun h ↦ absurd h hnotEvI⟩
    simp only [hx0, hx1, ↓reduceIte]; rw [add_comm]; exact hclose

/-- General coordinate sum formula for even-$r$ pan-$r$-agonals of `coordHypercube a₀ b`. -/
theorem coordHypercube_panRAgonal_sum_even {m r : ℕ} {R : Type*} [Semiring R]
    (a₀ : R) (b : Fin (2 * m + 1) → R) (p : Fin m → ZMod 4) (I : Finset (Fin m))
    (v : Fin m → ZMod 4) (hcard : I.card = r) (heven : Even r)
    (hvI : ∀ k ∈ I, v k = 1 ∨ v k = 3) (hvNot : ∀ k ∉ I, v k = 0) :
    let T : Finset (Fin (2 * m)) :=
      Finset.univ.filter fun idx ↦ (⟨idx.1 / 2, by omega⟩ : Fin m) ∈ I
    let x₀ := torusToHypercubeIso m p
    let U := vertexSupport x₀ \ T
    ∑ t : ZMod 4, coordHypercube a₀ b (torusToHypercubeIso m (p + t • v)) =
      if Even (vertexSupport x₀).card then
        4 * a₀ + 2 * ∑ i ∈ T, b i.succ + 4 * ∑ i ∈ U, b i.succ
      else
        4 * a₀ + 4 * b 0 + 2 * ∑ i ∈ T, b i.succ + 4 * ∑ i ∈ Tᶜ \ U, b i.succ := by
  dsimp only; rw [coordHypercube_panRAgonal_split a₀ b p I v hvI hvNot]
  have hp1 := (panRAgonal_parities p I v hvI hvNot).2.1
  have hEvI : Even I.card := hcard ▸ heven
  by_cases hx0 : Even (vertexSupport (torusToHypercubeIso m p)).card
  · have hx1 : Even (vertexSupport (torusToHypercubeIso m (p + (1 : ZMod 4) • v))).card :=
      hp1.mpr ⟨fun _ ↦ hEvI, fun _ ↦ hx0⟩
    simp only [hx0, hx1, ↓reduceIte, movingBits]
    calc _ = (2 * a₀ + 2 * a₀) +
              (∑ i ∈ movingBits I, b i.succ + ∑ i ∈ movingBits I, b i.succ) +
              (2 * ∑ i ∈ vertexSupport (torusToHypercubeIso m p) \ movingBits I, b i.succ +
                2 * ∑ i ∈ vertexSupport (torusToHypercubeIso m p) \ movingBits I, b i.succ) := by
              ac_rfl
      _ = _ := by rw [two_mul_add_two_mul, ← two_mul, two_mul_add_two_mul]; rfl
  · have hx1 : ¬ Even (vertexSupport (torusToHypercubeIso m (p + (1 : ZMod 4) • v))).card :=
      fun h ↦ hx0 ((hp1.mp h).mpr hEvI)
    simp only [hx0, hx1, ↓reduceIte, movingBits]
    calc _ = (2 * a₀ + 2 * a₀) + (2 * b 0 + 2 * b 0) +
              (∑ i ∈ movingBits I, b i.succ + ∑ i ∈ movingBits I, b i.succ) +
              (2 * ∑ i ∈ (movingBits I)ᶜ \
                  (vertexSupport (torusToHypercubeIso m p) \ movingBits I), b i.succ +
                2 * ∑ i ∈ (movingBits I)ᶜ \
                  (vertexSupport (torusToHypercubeIso m p) \ movingBits I), b i.succ) := by
              ac_rfl
      _ = _ := by
          rw [two_mul_add_two_mul, two_mul_add_two_mul, ← two_mul, two_mul_add_two_mul]; rfl

/-! #### Coordinate bijections for even and odd dimension (shared by Parts 2, 3, and 4) -/

private def localEvenSubset {n : ℕ} (x : Fin n → Bool) : Finset (Fin (n + 1)) :=
  if Even (vertexSupport x).card then (vertexSupport x).map (Fin.succEmb n)
  else insert 0 ((vertexSupport x)ᶜ.map (Fin.succEmb n))

private def evenCoordEquiv {n : ℕ} (hn : Even n) :
    (Fin n → Bool) ≃ {S : Finset (Fin (n + 1)) // Even S.card} where
  toFun x := ⟨localEvenSubset x, by
    unfold localEvenSubset; split_ifs with h
    · simpa using h
    · rw [Finset.card_insert_of_notMem (by simp), Finset.card_map, Finset.card_compl,
        Fintype.card_fin]
      have hle : (vertexSupport x).card ≤ n := by simpa using Finset.card_le_univ (vertexSupport x)
      rcases hn with ⟨m, rfl⟩; rcases Nat.not_even_iff_odd.mp h with ⟨k, hk⟩
      exact ⟨m - k, by omega⟩⟩
  invFun S :=
    let T : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.succ ∈ S.1
    if (0 : Fin (n + 1)) ∈ S.1 then vertexOfSubset Tᶜ else vertexOfSubset T
  left_inv x := by
    apply (vertexEquivFinset n).injective; dsimp only [localEvenSubset, vertexEquivFinset_apply]
    by_cases h : Even (vertexSupport x).card
    · have h0 : (0 : Fin (n + 1)) ∉ (vertexSupport x).map (Fin.succEmb n) := by simp
      simp only [h, ↓reduceIte, h0]; ext i; simp
    · simp only [h, ↓reduceIte, Finset.mem_insert_self]; ext i; simp
  right_inv S := by
    apply Subtype.ext; dsimp only [localEvenSubset]
    set T : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.succ ∈ S.1
    have hTmap : T.map (Fin.succEmb n) = S.1.erase 0 := by
      ext k; refine Fin.cases ?_ (fun i ↦ ?_) k <;> simp [T]
    have hTcard : T.card = (S.1.erase 0).card := by rw [← Finset.card_map (Fin.succEmb n), hTmap]
    by_cases h0 : (0 : Fin (n + 1)) ∈ S.1
    · simp only [h0, ↓reduceIte, vertexSupport_vertexOfSubset]
      have hodd : ¬ Even Tᶜ.card := by
        rw [Finset.card_compl, Fintype.card_fin, hTcard, Finset.card_erase_of_mem h0]
        have hpos : 0 < S.1.card := Finset.card_pos.mpr ⟨0, h0⟩
        have hle : S.1.card ≤ n + 1 := by simpa using Finset.card_le_univ S.1
        rcases hn with ⟨m, rfl⟩; rcases S.2 with ⟨k, hk⟩; rintro ⟨l, hl⟩; omega
      simp [hodd, hTmap, Finset.insert_erase h0]
    · simp only [h0, ↓reduceIte, vertexSupport_vertexOfSubset]
      have hev : Even T.card := by rw [hTcard, Finset.erase_eq_of_notMem h0]; exact S.2
      simp [hev, hTmap, Finset.erase_eq_of_notMem h0]

private theorem coordHypercube_eq_add_evenSubsetSums {n : ℕ} (hn : Even n) {R : Type*}
    [AddCommMonoid R] (a₀ : R) (b : Fin (n + 1) → R) (x : Fin n → Bool) :
    coordHypercube a₀ b x = a₀ + evenSubsetSums b (evenCoordEquiv hn x) := by
  by_cases h : Even (vertexSupport x).card
  · rw [coordHypercube_apply_even _ _ h]; simp [evenCoordEquiv, localEvenSubset, h]
  · rw [coordHypercube_apply_odd _ _ h]; simp [evenCoordEquiv, localEvenSubset, h, add_assoc]

private def oddCoordEquiv {n : ℕ} (hn : Odd n) :
    (Fin n → Bool) ≃ Bool × {S : Finset (Fin n) // Even S.card} where
  toFun x :=
    if h : Even (vertexSupport x).card then (false, ⟨vertexSupport x, h⟩)
    else (true, ⟨(vertexSupport x)ᶜ, by
      rw [Finset.card_compl, Fintype.card_fin]
      have hle : (vertexSupport x).card ≤ n := by simpa using Finset.card_le_univ (vertexSupport x)
      rcases hn with ⟨m, rfl⟩; rcases Nat.not_even_iff_odd.mp h with ⟨k, hk⟩
      exact ⟨m - k, by omega⟩⟩)
  invFun p := if p.1 then vertexOfSubset p.2.1ᶜ else vertexOfSubset p.2.1
  left_inv x := by by_cases h : Even (vertexSupport x).card <;> simp [h]
  right_inv p := by
    rcases p with ⟨flag, S⟩; cases flag
    · simp [S.2]
    · have hodd : ¬ Even S.1ᶜ.card := by
        rw [Finset.card_compl, Fintype.card_fin]
        have hle : S.1.card ≤ n := by simpa using Finset.card_le_univ S.1
        rcases hn with ⟨m, rfl⟩; rcases S.2 with ⟨k, hk⟩; rintro ⟨l, hl⟩; omega
      simp [hodd]

private theorem coordHypercube_eq_add_oddTranslateSums {n : ℕ} (hn : Odd n) {R : Type*}
    [AddCommMonoid R] (a₀ b₀ : R) (b : Fin n → R) (x : Fin n → Bool) :
    coordHypercube a₀ (Fin.cases b₀ b) x = a₀ + oddTranslateSums b₀ b (oddCoordEquiv hn x) := by
  by_cases h : Even (vertexSupport x).card
  · rw [coordHypercube_apply_even _ _ h]; simp [oddCoordEquiv, h]
  · rw [coordHypercube_apply_odd _ _ h]; simp [oddCoordEquiv, h, add_assoc]

/-! #### XOR translation invariance of pan-$r$-agonality and normal coordinate extraction -/

private theorem grayCode_xor_affine (c : Fin 2 → Bool) :
    ∃ (s d : ZMod 4), (s = 1 ∨ s = 3) ∧
      ∀ z : ZMod 4, grayCodeInv (fun b ↦ xor (grayCode z b) (c b)) = s * z + d := by
  have h : ∀ c₀ c₁ : Bool, ∃ (s d : ZMod 4), (s = 1 ∨ s = 3) ∧
      ∀ z : ZMod 4, grayCodeInv (fun b ↦ xor (grayCode z b) (if b = 0 then c₀ else c₁)) =
        s * z + d := by decide
  rcases h (c 0) (c 1) with ⟨s, d, hs, hsd⟩
  exact ⟨s, d, hs, fun z ↦ (by rw [← hsd z]; congr 1; funext b; fin_cases b <;> rfl)⟩

private theorem panRAgonal_xor_iff {m r : ℕ} {R : Type*} [AddCommMonoid R]
    (A : (Fin (2 * m) → Bool) → R) (v₀ : Fin (2 * m) → Bool) (C : R) :
    IsOrder4PanRAgonalWith ((A ∘ fun x i ↦ xor (x i) (v₀ i)) ∘ torusToHypercubeIso m) r C ↔
      IsOrder4PanRAgonalWith (A ∘ torusToHypercubeIso m) r C := by
  let τ : (Fin (2 * m) → Bool) → (Fin (2 * m) → Bool) := fun x i ↦ xor (x i) (v₀ i)
  have hτ_inv : ∀ x, τ (τ x) = x := fun x ↦ funext fun i ↦ by
    simp only [τ]; cases x i <;> cases v₀ i <;> rfl
  choose s d hs hsd using fun k : Fin m ↦ grayCode_xor_affine (fun b ↦ v₀ (pairBit k b))
  let φ : (Fin m → ZMod 4) → (Fin m → ZMod 4) := fun p k ↦ s k * p k + d k
  have hφ_iso : ∀ p, τ (torusToHypercubeIso m p) = torusToHypercubeIso m (φ p) := fun p ↦ by
    apply (torusToHypercubeIso m).symm.injective; rw [RelIso.symm_apply_apply]; funext k
    change grayCodeInv (fun b : Fin 2 ↦
      xor (torusToHypercubeIso m p (pairBit k b)) (v₀ (pairBit k b))) = s k * p k + d k
    simp_rw [torusToHypercubeIso_pairBit]; exact hsd k (p k)
  have hφ_inv : ∀ p, φ (φ p) = p := fun p ↦ (torusToHypercubeIso m).injective <| by
    rw [← hφ_iso, ← hφ_iso, hτ_inv]
  have hstep : ∀ (p v : Fin m → ZMod 4) (t : ZMod 4),
      φ (p + t • v) = φ p + t • (fun k ↦ s k * v k) := fun p v t ↦
    funext fun k ↦ by simp only [φ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hsv : ∀ {I : Finset (Fin m)} {v : Fin m → ZMod 4},
      (∀ k ∈ I, v k = 1 ∨ v k = 3) → (∀ k ∉ I, v k = 0) →
      (∀ k ∈ I, s k * v k = 1 ∨ s k * v k = 3) ∧ (∀ k ∉ I, s k * v k = 0) :=
    fun hvI hvNot ↦ ⟨fun k hk ↦ by
      rcases hs k with hsk | hsk <;> rcases hvI k hk with hvk | hvk <;> rw [hsk, hvk] <;> decide,
      fun k hk ↦ by rw [hvNot k hk, mul_zero]⟩
  rw [isOrder4PanRAgonalWith_iff, isOrder4PanRAgonalWith_iff]
  refine ⟨fun h p I v hcard hvI hvNot ↦ ?_, fun h p I v hcard hvI hvNot ↦ ?_⟩
  · obtain ⟨hsvI, hsvNot⟩ := hsv hvI hvNot
    refine (Finset.sum_congr rfl fun t _ ↦ ?_).trans
      (h (φ p) I (fun k ↦ s k * v k) hcard hsvI hsvNot)
    change A (torusToHypercubeIso m (p + t • v)) =
      A (τ (torusToHypercubeIso m (φ p + t • fun k ↦ s k * v k)))
    rw [hφ_iso, ← hstep, hφ_inv]
  · obtain ⟨hsvI, hsvNot⟩ := hsv hvI hvNot
    refine (Finset.sum_congr rfl fun t _ ↦ ?_).trans
      (h (φ p) I (fun k ↦ s k * v k) hcard hsvI hsvNot)
    change A (τ (torusToHypercubeIso m (p + t • v))) =
      A (torusToHypercubeIso m (φ p + t • fun k ↦ s k * v k))
    rw [hφ_iso, hstep]

private theorem magicFaced_even_coord_rep {m : ℕ} (hm : 1 ≤ m)
    {A : (Fin (2 * m) → Bool) → ℕ} (hA : IsMagicFaced A) :
    ∃ (v₀ : Fin (2 * m) → Bool) (b : Fin (2 * m + 1) → ℝ),
      (∀ x, (A (fun i ↦ xor (x i) (v₀ i)) : ℝ) = coordHypercube 1 b x) ∧
      Finset.univ.val.map b = 0 ::ₘ (Finset.range (2 * m)).val.map (fun k ↦ (2 : ℝ) ^ k) := by
  rcases hA.2.surjOn ⟨le_rfl, Nat.one_le_pow (2 * m) 2 (by norm_num)⟩ with ⟨v₀, _, hv0⟩
  let τ : (Fin (2 * m) → Bool) → (Fin (2 * m) → Bool) := fun x i ↦ xor (x i) (v₀ i)
  let A' : (Fin (2 * m) → Bool) → ℕ := A ∘ τ
  have hτ_inv : ∀ x, τ (τ x) = x := fun x ↦ funext fun i ↦ by
    simp only [τ]; cases x i <;> cases v₀ i <;> rfl
  have hτ_flip : ∀ (i : Fin (2 * m)) x, τ (flipBit i x) = flipBit i (τ x) := fun i x ↦
    funext fun j ↦ by
      by_cases hij : j = i
      · subst hij; simp only [τ, flipBit_apply_same]; cases x j <;> cases v₀ j <;> rfl
      · simp [τ, hij]
  have hτ_bij : Function.Bijective τ := Function.bijective_iff_has_inverse.mpr ⟨τ, hτ_inv, hτ_inv⟩
  have hA'0 : A' (fun _ ↦ false) = 1 := by
    simp [A', show τ (fun _ ↦ false) = v₀ from funext fun i ↦ by simp [τ], hv0]
  rcases (isFaceMagic_iff A).mp hA.1 with ⟨C, hAC⟩
  have hB_fm : IsFaceMagicWith (fun x ↦ (A' x : ℝ) - 1) ((C : ℝ) - 4) := by
    rw [isFaceMagicWith_iff] at hAC ⊢; intro x i j hij
    have hcast : (A (τ x) : ℝ) + (A (flipBit i (τ x)) : ℝ) + (A (flipBit j (τ x)) : ℝ) +
        (A (flipBit i (flipBit j (τ x))) : ℝ) = (C : ℝ) := by exact_mod_cast hAC (τ x) i j hij
    simp only [A', Function.comp_apply, hτ_flip]; linarith
  obtain ⟨a₀, b, hBeq, _⟩ :=
    exists_coordHypercube_of_isFaceMagicWith (by norm_num : IsUnit (2 : ℝ)) hB_fm
  have ha0 : a₀ = 0 := by
    have := congrFun hBeq (fun _ ↦ false); simp [hA'0] at this; exact this.symm
  subst ha0
  have hA'eq : ∀ x, (A' x : ℝ) = coordHypercube 1 b x := fun x ↦ by
    have h1 := congrFun hBeq x
    rw [coordHypercube_eq_evenCoordSubset] at h1; rw [coordHypercube_eq_evenCoordSubset]; linarith
  have hA'_bij : Set.BijOn A' Set.univ (Set.Icc 1 (2 ^ (2 * m))) :=
    ⟨fun x _ ↦ hA.2.mapsTo (Set.mem_univ (τ x)),
     fun _ _ _ _ h ↦ hτ_bij.1 (hA.2.injOn (Set.mem_univ _) (Set.mem_univ _) h),
     fun y hy ↦ by
      rcases hA.2.surjOn hy with ⟨z, _, rfl⟩; rcases hτ_bij.2 z with ⟨x, rfl⟩
      exact ⟨x, Set.mem_univ x, rfl⟩⟩
  have hB_bij : Set.BijOn (fun x ↦ (A' x : ℝ) - 1) Set.univ
      ((Nat.cast : ℕ → ℝ) '' (Finset.range (2 ^ (2 * m)) : Set ℕ)) := by
    refine ⟨fun x _ ↦ ?_, fun x _ y _ h ↦ hA'_bij.injOn (Set.mem_univ x) (Set.mem_univ y)
      (Nat.cast_injective (R := ℝ) (by linarith)), fun _ ⟨k, hk, hEq⟩ ↦ ?_⟩
    · rcases hA'_bij.mapsTo (Set.mem_univ x) with ⟨hlo, hhi⟩
      exact ⟨A' x - 1, Finset.mem_range.mpr (by omega), by rw [Nat.cast_sub hlo, Nat.cast_one]⟩
    · have hklt : k < 2 ^ (2 * m) := Finset.mem_range.mp hk
      rcases hA'_bij.surjOn (show k + 1 ∈ Set.Icc 1 (2 ^ (2 * m)) by constructor <;> omega) with
        ⟨x, _, hx⟩
      exact ⟨x, Set.mem_univ x, by dsimp only; rw [← hEq, hx, Nat.cast_add, Nat.cast_one]; ring⟩
  let e := evenCoordEquiv (even_two_mul m)
  have hev_bij : Set.BijOn (evenSubsetSums b) Set.univ
      ((Nat.cast : ℕ → ℝ) '' (Finset.range (2 ^ (2 * m)) : Set ℕ)) := by
    have hfun : (fun x ↦ (A' x : ℝ) - 1) = evenSubsetSums b ∘ e := funext fun x ↦ by
      rw [congrFun hBeq x, coordHypercube_eq_add_evenSubsetSums (even_two_mul m), zero_add]; rfl
    rw [hfun] at hB_bij
    exact ⟨fun S _ ↦ by simpa [Function.comp_apply] using hB_bij.mapsTo (Set.mem_univ (e.symm S)),
      fun S₁ _ S₂ _ hEq ↦ e.symm.injective
        (hB_bij.injOn (Set.mem_univ _) (Set.mem_univ _) (by simpa [Function.comp_apply] using hEq)),
      fun y hy ↦ by rcases hB_bij.surjOn hy with ⟨x, _, rfl⟩; exact ⟨e x, Set.mem_univ _, rfl⟩⟩
  exact ⟨v₀, b, hA'eq, evenSubsetSums_eq_range_of_even_ge_two (even_two_mul m) (by omega) b hev_bij⟩

private theorem sum_pow_two_real (k : ℕ) :
    ∑ i ∈ Finset.range k, (2 : ℝ) ^ i = (2 : ℝ) ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

private theorem sum_b_of_multiset {m : ℕ} {b : Fin (2 * m + 1) → ℝ}
    (hmap : Finset.univ.val.map b = 0 ::ₘ (Finset.range (2 * m)).val.map (fun k ↦ (2 : ℝ) ^ k)) :
    ∑ k : Fin (2 * m + 1), b k = (2 : ℝ) ^ (2 * m) - 1 := by
  have hs := congrArg Multiset.sum hmap; rw [Multiset.sum_cons, zero_add] at hs
  change ∑ k : Fin (2 * m + 1), b k = ∑ k ∈ Finset.range (2 * m), (2 : ℝ) ^ k at hs
  rw [hs, sum_pow_two_real]

/-- Theorem `thm:ragonal`(a): for odd `r` with `1 ≤ r ≤ m`, every pan-$r$-agonal of the order-4
compact hypercube `A ∘ torusToHypercubeIso m` sums to the magic constant `2^(2m+1) + 2`. -/
theorem panRAgonal_of_odd {m r : ℕ} (hr1 : 1 ≤ r) (hrm : r ≤ m) (hodd : Odd r)
    {A : (Fin (2 * m) → Bool) → ℕ} (hA : IsMagicFaced A) :
    IsOrder4PanRAgonalWith (A ∘ torusToHypercubeIso m) r (2 ^ (2 * m + 1) + 2) := by
  obtain ⟨v₀, b, hA'eq, hmap⟩ := magicFaced_even_coord_rep (le_trans hr1 hrm) hA
  rw [← panRAgonal_xor_iff A v₀, isOrder4PanRAgonalWith_iff]
  intro p I v hcard hvI hvNot
  have hsum_b := sum_b_of_multiset hmap
  have hreal : (∑ t : ZMod 4, (A (fun i ↦ xor (torusToHypercubeIso m (p + t • v) i) (v₀ i)) : ℝ)) =
      ((2 ^ (2 * m + 1) + 2 : ℕ) : ℝ) := by
    calc _ = ∑ t : ZMod 4, coordHypercube 1 b (torusToHypercubeIso m (p + t • v)) :=
              Finset.sum_congr rfl fun t _ ↦ hA'eq _
      _ = 4 * (1 : ℝ) + 2 * ∑ k : Fin (2 * m + 1), b k :=
              coordHypercube_panRAgonal_sum_odd 1 b p I v hcard hodd hvI hvNot
      _ = 4 * 1 + 2 * ((2 : ℝ) ^ (2 * m) - 1) := by rw [hsum_b]
      _ = ((2 ^ (2 * m + 1) + 2 : ℕ) : ℝ) := by push_cast; rw [pow_succ]; ring
  exact Nat.cast_injective (R := ℝ) (by simpa [Function.comp_apply] using hreal)

/-- Theorem `thm:ragonal`(b): for even `m ≥ 1`, every pan-$m$-agonal (great pandiagonal) of
`A ∘ torusToHypercubeIso m` sums to `2^(2m+1) + 2` if and only if `A` is associative. -/
theorem panRAgonal_self_of_even_iff {m : ℕ} (hm : 1 ≤ m) (heven : Even m)
    {A : (Fin (2 * m) → Bool) → ℕ} (hA : IsMagicFaced A) :
    IsOrder4PanRAgonalWith (A ∘ torusToHypercubeIso m) m (2 ^ (2 * m + 1) + 2) ↔
      IsAssociative A := by
  obtain ⟨v₀, b, hA'eq, hmap⟩ := magicFaced_even_coord_rep hm hA
  have hsum_b := sum_b_of_multiset hmap
  have hτ_anti : ∀ x : Fin (2 * m) → Bool,
      (fun i ↦ xor (antipode x i) (v₀ i)) = antipode (fun i ↦ xor (x i) (v₀ i)) :=
    fun x ↦ funext fun i ↦ by simp only [antipode_apply]; cases x i <;> cases v₀ i <;> rfl
  have hτ_inv : ∀ x : Fin (2 * m) → Bool, (fun i ↦ xor (xor (x i) (v₀ i)) (v₀ i)) = x :=
    fun x ↦ funext fun i ↦ by cases x i <;> cases v₀ i <;> rfl
  have hassoc_iff : IsAssociative A ↔ b 0 = 0 := by
    rw [← coordHypercube_isAssociative_iff_even (even_two_mul m) (by omega)
      (by norm_num : IsUnit (2 : ℝ)) 1 b, isAssociative_iff, isAssociative_iff]
    constructor
    · rintro ⟨D, hD⟩
      refine ⟨(D : ℝ), (isAssociativeWith_iff _ _).mpr fun x ↦ ?_⟩
      rw [← hA'eq x, ← hA'eq (antipode x), hτ_anti]
      exact_mod_cast (isAssociativeWith_iff A D).mp hD (fun i ↦ xor (x i) (v₀ i))
    · rintro ⟨D, hD⟩
      refine ⟨A v₀ + A (antipode v₀), (isAssociativeWith_iff _ _).mpr fun y ↦ ?_⟩
      have h0 := (isAssociativeWith_iff _ _).mp hD (fun _ ↦ false)
      have hy := (isAssociativeWith_iff _ _).mp hD (fun i ↦ xor (y i) (v₀ i))
      rw [← hA'eq, ← hA'eq, hτ_anti] at h0 hy
      rw [show (fun i ↦ xor false (v₀ i)) = v₀ from funext fun i ↦ by simp] at h0
      rw [hτ_inv] at hy
      exact Nat.cast_injective (R := ℝ) (by push_cast; linarith)
  rw [← panRAgonal_xor_iff A v₀, hassoc_iff, isOrder4PanRAgonalWith_iff]
  have hT_univ : (Finset.univ.filter fun idx : Fin (2 * m) ↦
      (⟨idx.1 / 2, by omega⟩ : Fin m) ∈ (Finset.univ : Finset (Fin m))) = Finset.univ := by
    ext i; simp
  constructor
  · intro h
    let p₀ : Fin m → ZMod 4 := (torusToHypercubeIso m).symm (fun _ ↦ false)
    have hx0 : torusToHypercubeIso m p₀ = fun _ ↦ false :=
      (torusToHypercubeIso m).apply_symm_apply _
    have hp := h p₀ Finset.univ (fun _ ↦ 1) (by simp) (fun _ _ ↦ Or.inl rfl)
      (fun k hk ↦ absurd (Finset.mem_univ k) hk)
    have hreal : ∑ t : ZMod 4, coordHypercube 1 b (torusToHypercubeIso m (p₀ + t • (fun _ ↦ 1))) =
        ((2 ^ (2 * m + 1) + 2 : ℕ) : ℝ) := by
      rw [← Finset.sum_congr rfl fun t _ ↦ hA'eq _]; exact_mod_cast hp
    have hform := coordHypercube_panRAgonal_sum_even 1 b p₀ Finset.univ (fun _ ↦ 1) (by simp)
      heven (fun _ _ ↦ Or.inl rfl) (fun k hk ↦ absurd (Finset.mem_univ k) hk)
    dsimp only at hform
    have hev0 : Even 0 := ⟨0, rfl⟩
    rw [hT_univ, hx0, vertexSupport_const_false, Finset.empty_sdiff, Finset.card_empty] at hform
    simp only [hev0, ↓reduceIte, Finset.sum_empty, mul_zero, add_zero] at hform
    rw [Fin.sum_univ_succ] at hsum_b; rw [hform] at hreal; push_cast at hreal
    rw [pow_succ] at hreal; linarith
  · intro hb0 p I v hcard hvI hvNot
    have hI : I = Finset.univ := Finset.eq_univ_of_card I (by simpa using hcard)
    subst hI
    have hform := coordHypercube_panRAgonal_sum_even 1 b p Finset.univ v hcard heven hvI hvNot
    dsimp only at hform
    rw [hT_univ, Finset.sdiff_eq_empty_iff_subset.mpr (Finset.subset_univ _), Finset.compl_univ,
      Finset.empty_sdiff, hb0] at hform
    simp only [Finset.sum_empty, mul_zero, add_zero] at hform
    rw [Fin.sum_univ_succ, hb0, zero_add] at hsum_b
    have hreal : (∑ t : ZMod 4, (A (fun i ↦ xor (torusToHypercubeIso m (p + t • v) i) (v₀ i)) : ℝ))
        = ((2 ^ (2 * m + 1) + 2 : ℕ) : ℝ) := by
      calc _ = ∑ t : ZMod 4, coordHypercube 1 b (torusToHypercubeIso m (p + t • v)) :=
                Finset.sum_congr rfl fun t _ ↦ hA'eq _
        _ = 4 * (1 : ℝ) + 2 * ∑ i : Fin (2 * m), b i.succ := by rw [hform]; split_ifs <;> rfl
        _ = 4 * 1 + 2 * ((2 : ℝ) ^ (2 * m) - 1) := by rw [hsum_b]
        _ = ((2 ^ (2 * m + 1) + 2 : ℕ) : ℝ) := by push_cast; rw [pow_succ]; ring
    exact Nat.cast_injective (R := ℝ) (by simpa [Function.comp_apply] using hreal)

/-- Theorem `thm:ragonal`(c): for even `r` with `1 ≤ r < m`, the pan-$r$-agonals of
`A ∘ torusToHypercubeIso m` do not all sum to a common value, regardless of `A`. -/
theorem not_panRAgonal_of_even_lt {m r : ℕ} (hr1 : 1 ≤ r) (hrm : r < m) (heven : Even r)
    {A : (Fin (2 * m) → Bool) → ℕ} (hA : IsMagicFaced A) :
    ¬ ∃ C, IsOrder4PanRAgonalWith (A ∘ torusToHypercubeIso m) r C := by
  rintro ⟨C, hC⟩
  obtain ⟨v₀, b, hA'eq, hmap⟩ := magicFaced_even_coord_rep (le_of_lt (lt_of_le_of_lt hr1 hrm)) hA
  rw [← panRAgonal_xor_iff A v₀, isOrder4PanRAgonalWith_iff] at hC
  obtain ⟨I, -, hIcard⟩ :=
    Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin m))) (by simpa using le_of_lt hrm)
  let v : Fin m → ZMod 4 := fun k ↦ if k ∈ I then 1 else 0
  have hvI : ∀ k ∈ I, v k = 1 ∨ v k = 3 := fun k hk ↦ Or.inl (by simp [v, hk])
  have hvNot : ∀ k ∉ I, v k = 0 := fun k hk ↦ by simp [v, hk]
  let T : Finset (Fin (2 * m)) := movingBits I
  have hTc_card : Tᶜ.card = 2 * (m - r) := by
    have hTeq : T = (I ×ˢ (Finset.univ : Finset (Fin 2))).map (pairBitEquiv m).toEmbedding := by
      ext idx
      simp only [T, movingBits, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Finset.mem_product, Equiv.coe_toEmbedding]
      exact ⟨fun h ↦ ⟨(pairBitEquiv m).symm idx, ⟨h, trivial⟩, (pairBitEquiv m).apply_symm_apply _⟩,
        fun ⟨p, ⟨hp, _⟩, heq⟩ ↦ by
          subst heq; rwa [show (⟨(pairBitEquiv m p).1 / 2, by omega⟩ : Fin m) = p.1 from
            Fin.ext (pairBit_div p.1 p.2)]⟩
    have hTcard : T.card = 2 * r := by
      rw [hTeq, Finset.card_map, Finset.card_product, hIcard, Finset.card_univ, Fintype.card_fin,
        mul_comm]
    rw [Finset.card_compl, Fintype.card_fin, hTcard]; omega
  have heval : ∀ (x : Fin (2 * m) → Bool), Even (vertexSupport x).card →
      4 * (1 : ℝ) + 2 * ∑ i ∈ T, b i.succ + 4 * ∑ i ∈ vertexSupport x \ T, b i.succ = (C : ℝ) := by
    intro x hxev
    let p : Fin m → ZMod 4 := (torusToHypercubeIso m).symm x
    have hf := coordHypercube_panRAgonal_sum_even 1 b p I v hIcard heven hvI hvNot
    dsimp only at hf; rw [(torusToHypercubeIso m).apply_symm_apply] at hf
    simp only [hxev, ↓reduceIte] at hf
    have hc : ∑ t : ZMod 4, coordHypercube 1 b (torusToHypercubeIso m (p + t • v)) = (C : ℝ) := by
      rw [← Finset.sum_congr rfl fun t _ ↦ hA'eq _]; exact_mod_cast hC p I v hIcard hvI hvNot
    exact hf.symm.trans hc
  have hsum0 := heval (fun _ ↦ false) (by simp)
  simp only [vertexSupport_const_false, Finset.empty_sdiff, Finset.sum_empty, mul_zero,
    add_zero] at hsum0
  have hsum1 := heval (vertexOfSubset Tᶜ)
    (by rw [vertexSupport_vertexOfSubset]; exact ⟨m - r, by omega⟩)
  rw [vertexSupport_vertexOfSubset, Finset.sdiff_eq_self_of_disjoint disjoint_compl_left] at hsum1
  have hsum_zero : ∑ i ∈ Tᶜ, b i.succ = 0 := by linarith
  have hb_nonneg : ∀ k : Fin (2 * m + 1), 0 ≤ b k := fun k ↦ by
    have hmem : b k ∈ 0 ::ₘ (Finset.range (2 * m)).val.map (fun j ↦ (2 : ℝ) ^ j) := by
      rw [← hmap]; exact Multiset.mem_map_of_mem b (Finset.mem_val.mpr (Finset.mem_univ k))
    rcases Multiset.mem_cons.mp hmem with h0 | hpow
    · rw [h0]
    · rcases Multiset.mem_map.mp hpow with ⟨j, _, hj⟩; rw [← hj]; positivity
  have hbi_zero : ∀ i ∈ Tᶜ, b i.succ = 0 := fun i hi ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hb_nonneg j.succ).mp hsum_zero i hi
  obtain ⟨i₁, hi₁, i₂, hi₂, hi12⟩ := Finset.one_lt_card.mp (by omega : 1 < Tᶜ.card)
  have hcount_ge2 : 2 ≤ Multiset.count (0 : ℝ) (Finset.univ.val.map b) := by
    have hsub := Multiset.map_le_map (f := b) (Finset.val_le_iff.mpr
      (Finset.subset_univ ({i₁.succ, i₂.succ} : Finset (Fin (2 * m + 1)))))
    have hpair : ({i₁.succ, i₂.succ} : Finset (Fin (2 * m + 1))).val.map b =
        (0 : ℝ) ::ₘ (0 : ℝ) ::ₘ 0 := by
      rw [Finset.insert_val_of_notMem (by simp [hi12]),
        Multiset.map_cons, Finset.singleton_val, Multiset.map_singleton,
        hbi_zero i₁ hi₁, hbi_zero i₂ hi₂]; rfl
    have hle := Multiset.count_le_of_le (0 : ℝ) hsub; rw [hpair] at hle; simpa using hle
  have hcount_eq1 : Multiset.count (0 : ℝ) (Finset.univ.val.map b) = 1 := by
    rw [hmap, Multiset.count_cons_self, Multiset.count_eq_zero.mpr (by
      simp only [Multiset.mem_map, not_exists, not_and]
      exact fun j _ h0 ↦ absurd h0 (pow_ne_zero j (by norm_num)))]
  omega

/-! ### Part 3: Non-normal face-magic entry multisets (Theorem `thm:entries`) -/

private theorem multiset_map_comp_equiv {α β γ : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (f : β → γ) : Finset.univ.val.map (fun a ↦ f (e a)) = Finset.univ.val.map f := by
  change Finset.univ.val.map (f ∘ e) = Finset.univ.val.map f
  rw [← Multiset.map_map]; congr 1
  exact congrArg Finset.val (show Finset.univ.map e.toEmbedding = Finset.univ by
    ext b; simp only [Finset.mem_map, Finset.mem_univ, Equiv.coe_toEmbedding, true_and, iff_true]
    exact ⟨e.symm b, by simp⟩)

/-- Theorem `thm:entries`(a): over any ring `R` in which `2` is a unit, for even `n`,
a multiset `E` arises as the entries of a face-magic `n`-cube iff `E` is a translate of the
even-sized subset sums of some `(n + 1)`-tuple `b`. -/
theorem exists_isFaceMagic_multiset_even {n : ℕ} (hn : Even n) {R : Type*} [Ring R]
    (h2 : IsUnit (2 : R)) (E : Multiset R) :
    (∃ A : (Fin n → Bool) → R, IsFaceMagic A ∧ Finset.univ.val.map A = E) ↔
      ∃ (a : R) (b : Fin (n + 1) → R),
        E = (Finset.univ : Finset {S : Finset (Fin (n + 1)) // Even S.card}).val.map
          (fun S ↦ a + evenSubsetSums b S) := by
  have hmap : ∀ (a : R) (b : Fin (n + 1) → R), Finset.univ.val.map (coordHypercube a b) =
      (Finset.univ : Finset {S : Finset (Fin (n + 1)) // Even S.card}).val.map
        (fun S ↦ a + evenSubsetSums b S) := fun a b ↦ by
    rw [show coordHypercube a b = fun x ↦ a + evenSubsetSums b (evenCoordEquiv hn x) from
      funext (coordHypercube_eq_add_evenSubsetSums hn a b)]
    exact multiset_map_comp_equiv (evenCoordEquiv hn) (fun S ↦ a + evenSubsetSums b S)
  refine ⟨fun ⟨A, hfm, hE⟩ ↦ ?_, fun ⟨a, b, hE⟩ ↦
    ⟨coordHypercube a b, coordHypercube_isFaceMagic a b, (hmap a b).trans hE.symm⟩⟩
  rcases (isFaceMagic_iff A).mp hfm with ⟨C, hAC⟩
  obtain ⟨a, b, rfl, _⟩ := exists_coordHypercube_of_isFaceMagicWith h2 hAC
  exact ⟨a, b, hE.symm.trans (hmap a b)⟩

/-- Theorem `thm:entries`(b): over any ring `R` in which `2` is a unit, for odd `n`,
a multiset `E` arises as the entries of a face-magic `n`-cube iff `E` is a translate of
`E₀ ∪ (b₀ + E₀)`, where `E₀` is the multiset of even-sized subset sums of some `n`-tuple `b`. -/
theorem exists_isFaceMagic_multiset_odd {n : ℕ} (hn : Odd n) {R : Type*} [Ring R]
    (h2 : IsUnit (2 : R)) (E : Multiset R) :
    (∃ A : (Fin n → Bool) → R, IsFaceMagic A ∧ Finset.univ.val.map A = E) ↔
      ∃ (a b₀ : R) (b : Fin n → R),
        E = (Finset.univ : Finset (Bool × {S : Finset (Fin n) // Even S.card})).val.map
          (fun p ↦ a + oddTranslateSums b₀ b p) := by
  have hmap : ∀ (a b₀ : R) (b : Fin n → R),
      Finset.univ.val.map (coordHypercube a (Fin.cases b₀ b)) =
        (Finset.univ : Finset (Bool × {S : Finset (Fin n) // Even S.card})).val.map
          (fun p ↦ a + oddTranslateSums b₀ b p) := fun a b₀ b ↦ by
    rw [show coordHypercube a (Fin.cases b₀ b) =
        fun x ↦ a + oddTranslateSums b₀ b (oddCoordEquiv hn x) from
        funext (coordHypercube_eq_add_oddTranslateSums hn a b₀ b)]
    exact multiset_map_comp_equiv (oddCoordEquiv hn) (fun p ↦ a + oddTranslateSums b₀ b p)
  refine ⟨fun ⟨A, hfm, hE⟩ ↦ ?_, fun ⟨a, b₀, b, hE⟩ ↦
    ⟨coordHypercube a (Fin.cases b₀ b), coordHypercube_isFaceMagic a _,
      (hmap a b₀ b).trans hE.symm⟩⟩
  rcases (isFaceMagic_iff A).mp hfm with ⟨C, hAC⟩
  obtain ⟨a, b', rfl, _⟩ := exists_coordHypercube_of_isFaceMagicWith h2 hAC
  have hb'_eq : b' = Fin.cases (b' 0) (fun i ↦ b' i.succ) := funext fun k ↦
    Fin.cases rfl (fun _ ↦ rfl) k
  refine ⟨a, b' 0, fun i ↦ b' i.succ, hE.symm.trans ?_⟩
  conv_lhs => rw [hb'_eq]
  exact hmap a (b' 0) (fun i ↦ b' i.succ)

/-! ### Part 4: Corollary `cor:entries` (sharp repairs and counterexample to literal statement) -/

/-- Sharp repair (a) of Corollary `cor:entries`: over any ring `R` with `2` invertible,
a multiset `E` arises as the entries of a *compact* order-4 magic hypercube of dimension `m` iff
`E` is a translate of the even-sized subset sums of some `(2m + 1)`-tuple `b`. -/
theorem exists_isOrder4Compact_multiset {m : ℕ} {R : Type*} [Ring R]
    (h2 : IsUnit (2 : R)) (E : Multiset R) :
    (∃ M : (Fin m → ZMod 4) → R, (∃ C, IsOrder4CompactWith M C) ∧ Finset.univ.val.map M = E) ↔
      ∃ (a : R) (b : Fin (2 * m + 1) → R),
        E = (Finset.univ : Finset {S : Finset (Fin (2 * m + 1)) // Even S.card}).val.map
          (fun S ↦ a + evenSubsetSums b S) := by
  rw [← exists_isFaceMagic_multiset_even (even_two_mul m) h2 E]
  refine ⟨fun ⟨M, ⟨C, hC⟩, hE⟩ ↦ ⟨M ∘ (torusToHypercubeIso m).symm, ⟨C, ?_⟩,
      (multiset_map_comp_equiv (torusToHypercubeIso m).symm.toEquiv M).trans hE⟩,
    fun ⟨A, hfm, hE⟩ ↦ ?_⟩
  · rw [← isOrder4CompactWith_iff_isFaceMagicWith]
    rwa [show (M ∘ (torusToHypercubeIso m).symm) ∘ torusToHypercubeIso m = M from
      funext fun p ↦ by simp]
  · rcases (isFaceMagic_iff A).mp hfm with ⟨C, hAC⟩
    exact ⟨A ∘ torusToHypercubeIso m, ⟨C, (isOrder4CompactWith_iff_isFaceMagicWith A C).mpr hAC⟩,
      (multiset_map_comp_equiv (torusToHypercubeIso m).toEquiv A).trans hE⟩

/-- Sharp repair (b) of Corollary `cor:entries`: over any ring `R` with `2` invertible,
a multiset `E` arises as the entries of a *most-perfect* order-4 magic hypercube of dimension `m`
iff `E` is a translate of *all* subset sums of some `(2m)`-tuple `b`. -/
theorem exists_isOrder4MostPerfect_multiset {m : ℕ} {R : Type*} [Ring R]
    (h2 : IsUnit (2 : R)) (E : Multiset R) :
    (∃ M : (Fin m → ZMod 4) → R,
        (∃ C, IsOrder4MostPerfectWith M C) ∧ Finset.univ.val.map M = E) ↔
      ∃ (a : R) (b : Fin (2 * m) → R),
        E = (Finset.univ : Finset (Finset (Fin (2 * m)))).val.map
          (fun S ↦ a + allSubsetSums b S) := by
  have hmap_b0 : ∀ (a : R) (b : Fin (2 * m) → R),
      Finset.univ.val.map (coordHypercube a (Fin.cases 0 b)) =
        (Finset.univ : Finset (Finset (Fin (2 * m)))).val.map (fun S ↦ a + allSubsetSums b S) := by
    intro a b; let b0 : Fin (2 * m + 1) → R := Fin.cases 0 b
    rw [show coordHypercube a b0 = fun x ↦ a + evenSubsetSums b0 (evenCoordEquiv (even_two_mul m) x)
        from funext (coordHypercube_eq_add_evenSubsetSums (even_two_mul m) a b0),
      multiset_map_comp_equiv (evenCoordEquiv (even_two_mul m)) (fun S ↦ a + evenSubsetSums b0 S),
      ← multiset_map_comp_equiv (evenSubsetsEquiv (2 * m)) (fun S ↦ a + evenSubsetSums b0 S)]
    congr 1; funext T; simp only [evenSubsetsEquiv_sum_of_zero b0 rfl T]; rfl
  constructor
  · rintro ⟨M, ⟨C, hC⟩, rfl⟩
    let A : (Fin (2 * m) → Bool) → R := M ∘ (torusToHypercubeIso m).symm
    have hM_eq : M = A ∘ torusToHypercubeIso m := funext fun p ↦ by simp [A]
    rw [hM_eq, isOrder4MostPerfectWith_iff_isFaceMagicWith_and_isAssociativeWith] at hC
    rcases hC with ⟨hfm, D, _, hassoc⟩
    obtain ⟨a, b', hAeq, _⟩ := exists_coordHypercube_of_isFaceMagicWith h2 hfm
    let b : Fin (2 * m) → R := fun i ↦ b' i.succ
    have hA_b0 : A = coordHypercube a (Fin.cases 0 b) := by
      rcases Nat.eq_zero_or_pos m with rfl | hmpos
      · funext x
        have : IsEmpty (Fin (2 * 0)) := ⟨fun i ↦ Fin.elim0 i⟩
        have hx : vertexSupport x = ∅ := Finset.eq_empty_of_isEmpty _
        have hev : Even (vertexSupport x).card := by simp [hx]
        rw [hAeq, coordHypercube_apply_even _ _ hev, coordHypercube_apply_even _ _ hev, hx]; simp
      · have hb'0 : b' 0 = 0 :=
          (coordHypercube_isAssociative_iff_even (even_two_mul m) (by omega) h2 a b').mp
            (hAeq ▸ (isAssociative_iff _).mpr ⟨D, hassoc⟩)
        rw [hAeq, show b' = Fin.cases 0 b from funext fun k ↦ Fin.cases hb'0 (fun _ ↦ rfl) k]
    refine ⟨a, b, ?_⟩
    rw [hM_eq]
    exact (multiset_map_comp_equiv (torusToHypercubeIso m).toEquiv A).trans (by rw [hA_b0, hmap_b0])
  · rintro ⟨a, b, rfl⟩
    let b0 : Fin (2 * m + 1) → R := Fin.cases 0 b
    let A : (Fin (2 * m) → Bool) → R := coordHypercube a b0
    have hassoc : IsAssociativeWith A (2 * a + ∑ i : Fin (2 * m), b i) := by
      rw [isAssociativeWith_iff]; intro x; rw [coordHypercube_add_antipode_even (even_two_mul m)]
      simp only [b0, Fin.cases_zero, Fin.cases_succ, mul_zero, add_zero, ite_self]
    have hD : (2 * a + ∑ i : Fin (2 * m), b i) + (2 * a + ∑ i : Fin (2 * m), b i) =
        4 * a + 2 * ∑ k : Fin (2 * m + 1), b0 k := by
      rw [Fin.sum_univ_succ]; simp only [b0, Fin.cases_zero, Fin.cases_succ, zero_add]
      calc (2 * a + ∑ i : Fin (2 * m), b i) + (2 * a + ∑ i : Fin (2 * m), b i)
          = (2 * a + 2 * a) + (∑ i : Fin (2 * m), b i + ∑ i : Fin (2 * m), b i) := by ac_rfl
        _ = 4 * a + 2 * ∑ i : Fin (2 * m), b i := by rw [two_mul_add_two_mul, ← two_mul]
    exact ⟨A ∘ torusToHypercubeIso m,
      ⟨_, (isOrder4MostPerfectWith_iff_isFaceMagicWith_and_isAssociativeWith A _).mpr
        ⟨coordHypercube_isFaceMagicWith a b0, _, hD, hassoc⟩⟩,
      (multiset_map_comp_equiv (torusToHypercubeIso m).toEquiv A).trans (hmap_b0 a b)⟩

/-- Counterexample to the literal statement of Corollary `cor:entries`: for `m = 1`, `a = 0`, and
`b = ![1, 2, 4]`, the even-sized subset sums `{0, 3, 5, 6}` cannot be arranged as a most-perfect
order-4 magic hypercube of dimension `1` (completeness fails). -/
theorem not_cor_entries_literal :
    ∃ (a : ℚ) (b : Fin 3 → ℚ),
      let E := (Finset.univ : Finset {S : Finset (Fin 3) // Even S.card}).val.map
        (fun S ↦ a + evenSubsetSums b S)
      ¬ ∃ M : (Fin 1 → ZMod 4) → ℚ,
        (∃ C, IsOrder4MostPerfectWith M C) ∧ Finset.univ.val.map M = E := by
  refine ⟨0, ![1, 2, 4], ?_⟩; dsimp only; rintro ⟨M, ⟨C, hMP⟩, hE⟩
  have hval : (Finset.univ : Finset {S : Finset (Fin 3) // Even S.card}).val.map Subtype.val =
      Multiset.ofList [(∅ : Finset (Fin 3)), {0, 1}, {0, 2}, {1, 2}] := by decide
  have hE_eq : (Finset.univ : Finset {S : Finset (Fin 3) // Even S.card}).val.map
      (fun S ↦ (0 : ℚ) + evenSubsetSums ![1, 2, 4] S) = Multiset.ofList [(0 : ℚ), 3, 5, 6] := by
    rw [show (Finset.univ : Finset {S : Finset (Fin 3) // Even S.card}).val.map
        (fun S ↦ (0 : ℚ) + evenSubsetSums ![1, 2, 4] S) =
        ((Finset.univ : Finset {S : Finset (Fin 3) // Even S.card}).val.map Subtype.val).map
          (fun S : Finset (Fin 3) ↦ ∑ i ∈ S, (![1, 2, 4] : Fin 3 → ℚ) i) by
      rw [Multiset.map_map]; congr 1; funext S; simp [evenSubsetSums_apply], hval]
    simp only [Multiset.map_coe, List.map_cons, List.map_nil, Finset.sum_empty,
      Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1), Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2),
      Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2),
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]; norm_num
  rw [hE_eq] at hE
  rcases (isOrder4MostPerfectWith_iff M C).mp hMP with ⟨_, _, D, _, hcomp⟩
  rw [isOrder4CompleteWith_iff] at hcomp
  have hsum_M : ∑ p : Fin 1 → ZMod 4, M p = 14 := by
    have := congrArg Multiset.sum hE; simp at this; linarith
  have hsum_2D : ∑ p : Fin 1 → ZMod 4, M p = 2 * D := by
    let e : ZMod 4 ≃ (Fin 1 → ZMod 4) := (Equiv.funUnique (Fin 1) (ZMod 4)).symm
    rw [← Equiv.sum_comp e, sum_zmod4]
    have h02 := hcomp (e 0); have h13 := hcomp (e 1)
    rw [show e 0 + (fun _ : Fin 1 ↦ (2 : ZMod 4)) = e 2 from funext fun i ↦ by fin_cases i; decide]
      at h02
    rw [show e 1 + (fun _ : Fin 1 ↦ (2 : ZMod 4)) = e 3 from funext fun i ↦ by fin_cases i; decide]
      at h13
    linarith
  rcases Multiset.mem_map.mp (show (0 : ℚ) ∈ Finset.univ.val.map M by rw [hE]; simp) with
    ⟨p, _, hp0⟩
  have h7_mem : (7 : ℚ) ∈ Multiset.ofList [(0 : ℚ), 3, 5, 6] := by
    rw [← hE, ← show M (p + fun _ ↦ 2) = 7 by linarith [hcomp p]]
    exact Multiset.mem_map_of_mem M (Finset.mem_val.mpr (Finset.mem_univ _))
  simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at h7_mem
  norm_num at h7_mem

/-! ### Part 5: Positive-characteristic counterexample over $\mathbb{F}_{17}$ (Example `ex:f17`) -/

/-- The standard magic-faced tesseract over $\mathbb{F}_{17}$ (`a₀ = 1`, `b = (0,1,2,4,8)`). -/
def f17StandardTesseract : (Fin 4 → Bool) → ZMod 17 := coordHypercube 1 ![0, 1, 2, 4, 8]

/-- The exotic magic-faced tesseract over $\mathbb{F}_{17}$ (`a₀ = 1`, `b = (0,5,6,7,14)`). -/
def f17ExoticTesseract : (Fin 4 → Bool) → ZMod 17 := coordHypercube 1 ![0, 5, 6, 7, 14]

/-- `f17StandardTesseract` is face-magic with magic constant `0 : ZMod 17` (`34 ≡ 0 mod 17`). -/
theorem f17StandardTesseract_isFaceMagicWith : IsFaceMagicWith f17StandardTesseract 0 := by
  have h := coordHypercube_isFaceMagicWith (1 : ZMod 17) ![0, 1, 2, 4, 8]
  rwa [show 4 * (1 : ZMod 17) + 2 * ∑ k : Fin 5, (![0, 1, 2, 4, 8] : Fin 5 → ZMod 17) k = 0 by
    decide] at h

/-- `f17ExoticTesseract` is face-magic with magic constant `0 : ZMod 17` (`68 ≡ 0 mod 17`). -/
theorem f17ExoticTesseract_isFaceMagicWith : IsFaceMagicWith f17ExoticTesseract 0 := by
  have h := coordHypercube_isFaceMagicWith (1 : ZMod 17) ![0, 5, 6, 7, 14]
  rwa [show 4 * (1 : ZMod 17) + 2 * ∑ k : Fin 5, (![0, 5, 6, 7, 14] : Fin 5 → ZMod 17) k = 0 by
    decide] at h

/-- `f17StandardTesseract` is associative with antipodal sum `0 : ZMod 17` (`17 ≡ 0 mod 17`). -/
theorem f17StandardTesseract_isAssociativeWith : IsAssociativeWith f17StandardTesseract 0 := by
  rw [isAssociativeWith_iff]; intro x
  rw [f17StandardTesseract, coordHypercube_add_antipode_even (by decide : Even 4)]
  split_ifs <;> decide

/-- `f17ExoticTesseract` is associative with antipodal sum `0 : ZMod 17` (`34 ≡ 0 mod 17`). -/
theorem f17ExoticTesseract_isAssociativeWith : IsAssociativeWith f17ExoticTesseract 0 := by
  rw [isAssociativeWith_iff]; intro x
  rw [f17ExoticTesseract, coordHypercube_add_antipode_even (by decide : Even 4)]
  split_ifs <;> decide

private theorem zmod17_multiset_eq_Icc (f : (Fin 4 → Bool) → ZMod 17)
    (hinj : Function.Injective f) (hnz : ∀ x, f x ≠ 0) :
    Finset.univ.val.map f = (Finset.Icc 1 16).val.map (Nat.cast : ℕ → ZMod 17) := by
  have hnd2 : ((Finset.Icc 1 16).val.map (Nat.cast : ℕ → ZMod 17)).Nodup :=
    (Finset.Icc 1 16).nodup.map_on fun a ha b hb hab ↦ by
      simp only [Finset.mem_val, Finset.mem_Icc] at ha hb
      have hval := congrArg ZMod.val hab
      rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
  have himg : Finset.univ.image f = Finset.univ.erase (0 : ZMod 17) :=
    Finset.eq_of_subset_of_card_le
      (fun _ hz ↦ let ⟨x, _, hx⟩ := Finset.mem_image.mp hz
        hx ▸ Finset.mem_erase.mpr ⟨hnz x, Finset.mem_univ _⟩)
      (by rw [Finset.card_image_of_injective _ hinj, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, ZMod.card]; decide)
  refine (Multiset.Nodup.ext (Finset.univ.nodup.map hinj) hnd2).mpr fun y ↦ ?_
  have h1 : y ∈ Finset.univ.val.map f ↔ y ≠ 0 := by
    simpa [Finset.mem_image, Multiset.mem_map] using
      (show y ∈ Finset.univ.image f ↔ y ∈ Finset.univ.erase (0 : ZMod 17) by rw [himg])
  refine h1.trans ⟨fun hy0 ↦ ?_, fun hy ↦ ?_⟩
  · simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_Icc]
    exact ⟨y.val, ⟨by have : y.val ≠ 0 := fun h ↦ hy0 ((ZMod.val_eq_zero y).mp h); omega,
      by have := y.val_lt; omega⟩, ZMod.natCast_zmod_val y⟩
  · simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_Icc] at hy
    rcases hy with ⟨k, ⟨h1, h16⟩, hk⟩; intro h0
    have := congrArg ZMod.val (hk.trans h0)
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at this; omega

private theorem f17StandardTesseract_injective : Function.Injective f17StandardTesseract :=
  fun x y h ↦ (show ∀ a b : Fin 4 → Bool,
    f17StandardTesseract a = f17StandardTesseract b → a = b by decide) x y h

/-- `f17StandardTesseract` has entry multiset `{1, 2, ..., 16} ⊂ ZMod 17`. -/
theorem f17StandardTesseract_multiset :
    Finset.univ.val.map f17StandardTesseract =
      (Finset.Icc 1 16).val.map (Nat.cast : ℕ → ZMod 17) :=
  zmod17_multiset_eq_Icc f17StandardTesseract f17StandardTesseract_injective (by decide)

/-- `f17ExoticTesseract` has the exact same entry multiset `{1, 2, ..., 16} ⊂ ZMod 17`. -/
theorem f17ExoticTesseract_multiset :
    Finset.univ.val.map f17ExoticTesseract =
      (Finset.Icc 1 16).val.map (Nat.cast : ℕ → ZMod 17) :=
  zmod17_multiset_eq_Icc f17ExoticTesseract (fun x y h ↦ (show ∀ a b : Fin 4 → Bool,
    f17ExoticTesseract a = f17ExoticTesseract b → a = b by decide) x y h) (by decide)

/-- `f17StandardTesseract ∘ torusToHypercubeIso 2` is a most-perfect $4 \times 4$ magic square
over $\mathbb{F}_{17}$ with magic constant `0`. -/
theorem f17StandardSquare_isMostPerfect :
    IsOrder4MostPerfectWith (f17StandardTesseract ∘ torusToHypercubeIso 2) 0 :=
  (isOrder4MostPerfectWith_iff_isFaceMagicWith_and_isAssociativeWith _ 0).mpr
    ⟨f17StandardTesseract_isFaceMagicWith, 0, by simp, f17StandardTesseract_isAssociativeWith⟩

/-- `f17ExoticTesseract ∘ torusToHypercubeIso 2` is a most-perfect $4 \times 4$ magic square
over $\mathbb{F}_{17}$ with magic constant `0`. -/
theorem f17ExoticSquare_isMostPerfect :
    IsOrder4MostPerfectWith (f17ExoticTesseract ∘ torusToHypercubeIso 2) 0 :=
  (isOrder4MostPerfectWith_iff_isFaceMagicWith_and_isAssociativeWith _ 0).mpr
    ⟨f17ExoticTesseract_isFaceMagicWith, 0, by simp, f17ExoticTesseract_isAssociativeWith⟩

/-- `f17StandardTesseract ∘ torusToHypercubeIso 2` lies in the `W(B_4)`-orbit of the Khajuraho
magic square reduced modulo `17`. -/
theorem f17StandardSquare_in_khajuraho_orbit :
    ∃ g : Hyperoctahedral 4,
      (fun p : Fin 2 → ZMod 4 ↦ (khajurahoSquare p : ZMod 17)) =
        f17StandardTesseract ∘ hyperoctahedralToHypercubeAut 4 g ∘ torusToHypercubeIso 2 := by
  let φ : SimpleGraph.hypercubeGraph 4 ≃g SimpleGraph.hypercubeGraph 4 :=
    SimpleGraph.hypercubeGraphPermFlip (Equiv.addRight (1 : Fin 4)) ![false, true, true, false]
  refine ⟨hypercubeAutEquivHyperoctahedral 4 φ, ?_⟩
  have hφ : hyperoctahedralToHypercubeAut 4 (hypercubeAutEquivHyperoctahedral 4 φ) = φ := by
    change (hypercubeAutEquivHyperoctahedral 4).symm (hypercubeAutEquivHyperoctahedral 4 φ) = φ
    exact (hypercubeAutEquivHyperoctahedral 4).symm_apply_apply φ
  rw [hφ]; funext p
  exact (show ∀ q : Fin 2 → ZMod 4,
    (khajurahoSquare q : ZMod 17) = f17StandardTesseract (φ (torusToHypercubeIso 2 q)) by decide) p

private theorem f17_not_equiv_of_map {f : (Fin 4 → Bool) → (Fin 4 → Bool)}
    (hf : f17ExoticTesseract = f17StandardTesseract ∘ f)
    (hmap : (SimpleGraph.hypercubeGraph 4).Adj (f ![false, false, false, false])
      (f ![false, true, true, false]) →
      (foldedHypercubeGraph 4).Adj ![false, false, false, false] ![false, true, true, false]) :
    False := by
  have hf0 : f ![false, false, false, false] = ![false, false, false, false] :=
    f17StandardTesseract_injective <| by
      have := congrFun hf ![false, false, false, false]
      simpa [show f17ExoticTesseract ![false, false, false, false] = 1 by decide,
        show f17StandardTesseract ![false, false, false, false] = 1 by decide] using this.symm
  have hf1 : f ![false, true, true, false] = ![false, true, false, false] :=
    f17StandardTesseract_injective <| by
      have := congrFun hf ![false, true, true, false]
      simpa [show f17ExoticTesseract ![false, true, true, false] = 14 by decide,
        show f17StandardTesseract ![false, true, false, false] = 14 by decide] using this.symm
  have hnot_y : ¬ (foldedHypercubeGraph 4).Adj ![false, false, false, false]
      ![false, true, true, false] := by
    rw [foldedHypercubeGraph_adj, hypercubeGraph_adj_iff_flipBit]
    rintro (⟨i, hi⟩ | ⟨_, hanti⟩)
    · fin_cases i <;> exact absurd hi (by decide)
    · exact absurd hanti (by decide)
  exact hnot_y <| hmap <| by
    rw [hf0, hf1]; exact hypercubeGraph_adj_iff_flipBit.mpr ⟨1, by decide⟩

/-- Example `ex:f17` (Figure `fig:f17example`): `f17ExoticTesseract` is not related to
`f17StandardTesseract` by any automorphism of the folded hypercube graph `FQ_4` (since `1` and
`14` are adjacent in `f17StandardTesseract` on `Q_4`, hence on `FQ_4`, whereas the unique vertices
with values `1` and `14` in `f17ExoticTesseract` are not adjacent in `FQ_4`). -/
theorem f17ExoticTesseract_not_foldedAut_equiv :
    ¬ ∃ ψ : foldedHypercubeGraph 4 ≃g foldedHypercubeGraph 4,
        f17ExoticTesseract = f17StandardTesseract ∘ ψ :=
  fun ⟨ψ, hψ⟩ ↦ f17_not_equiv_of_map hψ fun h ↦
    ψ.map_rel_iff.mp (hypercubeGraph_le_foldedHypercubeGraph 4 h)

/-- In particular, `f17ExoticTesseract` is not related to `f17StandardTesseract` by any
automorphism of the hypercube graph `Q_4` (i.e., by the hyperoctahedral group `W(B_4)`). -/
theorem f17ExoticTesseract_not_hypercubeAut_equiv :
    ¬ ∃ φ : SimpleGraph.hypercubeGraph 4 ≃g SimpleGraph.hypercubeGraph 4,
        f17ExoticTesseract = f17StandardTesseract ∘ φ :=
  fun ⟨φ, hφ⟩ ↦ f17_not_equiv_of_map hφ fun h ↦
    hypercubeGraph_le_foldedHypercubeGraph 4 (φ.map_rel_iff.mp h)

/-- The nonstandard most-perfect $4 \times 4$ magic square over $\mathbb{F}_{17}$ from the
right-hand panel of Figure `fig:khajuraho_f17`. -/
def f17KhajurahoExoticMatrix : Matrix (Fin 4) (Fin 4) (ZMod 17) :=
  !![14, 9, 1, 10;
     6, 5, 2, 4;
     16, 7, 3, 8;
     15, 13, 11, 12]

theorem f17KhajurahoExoticMatrix_def :
    f17KhajurahoExoticMatrix =
      !![(14 : ZMod 17), 9, 1, 10;
         6, 5, 2, 4;
         16, 7, 3, 8;
         15, 13, 11, 12] := by
  rfl

/-- The nonstandard most-perfect $4 \times 4$ magic square over $\mathbb{F}_{17}$ from Figure
`fig:khajuraho_f17`, indexed by `(Fin 2 → ZMod 4)`. -/
def f17KhajurahoExoticSquare (p : Fin 2 → ZMod 4) : ZMod 17 :=
  f17KhajurahoExoticMatrix ⟨(p 0).val, (p 0).val_lt⟩ ⟨(p 1).val, (p 1).val_lt⟩

theorem f17KhajurahoExoticSquare_def :
    f17KhajurahoExoticSquare = fun p ↦
      f17KhajurahoExoticMatrix ⟨(p 0).val, (p 0).val_lt⟩ ⟨(p 1).val, (p 1).val_lt⟩ := by
  rfl

@[simp]
theorem f17KhajurahoExoticSquare_apply (p : Fin 2 → ZMod 4) :
    f17KhajurahoExoticSquare p =
      f17KhajurahoExoticMatrix ⟨(p 0).val, (p 0).val_lt⟩ ⟨(p 1).val, (p 1).val_lt⟩ := by
  rfl

private def khajurahoTesseractIso :
    SimpleGraph.hypercubeGraph 4 ≃g SimpleGraph.hypercubeGraph 4 :=
  SimpleGraph.hypercubeGraphPermFlip (Equiv.addRight (1 : Fin 4)) ![false, true, true, false]

private theorem khajurahoTesseractIso_antipode (z : Fin 4 → Bool) :
    khajurahoTesseractIso (antipode z) = antipode (khajurahoTesseractIso z) := by
  funext i
  simp only [khajurahoTesseractIso, SimpleGraph.hypercubeGraphPermFlip_apply, antipode_apply]
  cases z ((Equiv.addRight (1 : Fin 4)) i) <;>
    cases (![false, true, true, false] : Fin 4 → Bool) i <;> rfl

private theorem khajurahoTesseractIso_flipBit (k : Fin 4) (z : Fin 4 → Bool) :
    khajurahoTesseractIso (flipBit k z) =
      flipBit ((Equiv.addRight (1 : Fin 4)).symm k) (khajurahoTesseractIso z) := by
  funext i
  by_cases hi : i = (Equiv.addRight (1 : Fin 4)).symm k
  · subst hi
    simp only [khajurahoTesseractIso, SimpleGraph.hypercubeGraphPermFlip_apply,
      Equiv.apply_symm_apply, flipBit_apply_same]
    cases z k <;>
      cases (![false, true, true, false] : Fin 4 → Bool)
        ((Equiv.addRight (1 : Fin 4)).symm k) <;>
      rfl
  · have hsi : Equiv.addRight (1 : Fin 4) i ≠ k :=
      fun h ↦ hi (by rw [← h, Equiv.symm_apply_apply])
    simp only [khajurahoTesseractIso, SimpleGraph.hypercubeGraphPermFlip_apply,
      flipBit_apply_ne hsi, flipBit_apply_ne hi]

private def khajurahoTesseractFoldedIso :
    foldedHypercubeGraph 4 ≃g foldedHypercubeGraph 4 where
  toEquiv := khajurahoTesseractIso.toEquiv
  map_rel_iff' := by
    intro x y
    change (foldedHypercubeGraph 4).Adj (khajurahoTesseractIso x) (khajurahoTesseractIso y) ↔
      (foldedHypercubeGraph 4).Adj x y
    rw [foldedHypercubeGraph_adj, foldedHypercubeGraph_adj]
    have hq4 := khajurahoTesseractIso.map_rel_iff' (a := x) (b := y)
    change (SimpleGraph.hypercubeGraph 4).Adj (khajurahoTesseractIso x) (khajurahoTesseractIso y) ↔
      (SimpleGraph.hypercubeGraph 4).Adj x y at hq4
    constructor
    · rintro (hq | ⟨hne, heq⟩)
      · exact Or.inl (hq4.mp hq)
      · exact Or.inr ⟨khajurahoTesseractIso.injective.ne_iff.mp hne,
          khajurahoTesseractIso.injective (heq.trans (khajurahoTesseractIso_antipode x).symm)⟩
    · rintro (hq | ⟨hne, heq⟩)
      · exact Or.inl (hq4.mpr hq)
      · exact Or.inr ⟨khajurahoTesseractIso.injective.ne_iff.mpr hne,
          heq ▸ khajurahoTesseractIso_antipode x⟩

private theorem f17KhajurahoExoticSquare_eq_exoticTesseract :
    f17KhajurahoExoticSquare =
      f17ExoticTesseract ∘ khajurahoTesseractIso ∘ torusToHypercubeIso 2 := by
  funext p
  exact (show ∀ q : Fin 2 → ZMod 4,
    f17KhajurahoExoticSquare q =
      f17ExoticTesseract (khajurahoTesseractIso (torusToHypercubeIso 2 q)) by decide) p

/-- The right-hand $4 \times 4$ magic square of Figure `fig:khajuraho_f17` lies in the
`W(B_4)`-orbit of `f17ExoticTesseract`. -/
theorem f17KhajurahoExoticSquare_in_exotic_orbit :
    ∃ g : Hyperoctahedral 4,
      f17KhajurahoExoticSquare =
        f17ExoticTesseract ∘ hyperoctahedralToHypercubeAut 4 g ∘ torusToHypercubeIso 2 := by
  refine ⟨hypercubeAutEquivHyperoctahedral 4 khajurahoTesseractIso, ?_⟩
  have hφ : hyperoctahedralToHypercubeAut 4
      (hypercubeAutEquivHyperoctahedral 4 khajurahoTesseractIso) = khajurahoTesseractIso := by
    change (hypercubeAutEquivHyperoctahedral 4).symm
      (hypercubeAutEquivHyperoctahedral 4 khajurahoTesseractIso) = khajurahoTesseractIso
    exact (hypercubeAutEquivHyperoctahedral 4).symm_apply_apply khajurahoTesseractIso
  rw [hφ]
  exact f17KhajurahoExoticSquare_eq_exoticTesseract

/-- `f17KhajurahoExoticSquare` has entry multiset `{1, 2, ..., 16} ⊂ ZMod 17`. -/
theorem f17KhajurahoExoticSquare_multiset :
    Finset.univ.val.map f17KhajurahoExoticSquare =
      (Finset.Icc 1 16).val.map (Nat.cast : ℕ → ZMod 17) := by
  rw [f17KhajurahoExoticSquare_eq_exoticTesseract]
  let e : (Fin 2 → ZMod 4) ≃ (Fin 4 → Bool) :=
    (torusToHypercubeIso 2).toEquiv.trans khajurahoTesseractIso.toEquiv
  change Finset.univ.val.map (fun p ↦ f17ExoticTesseract (e p)) = _
  rw [multiset_map_comp_equiv e f17ExoticTesseract]
  exact f17ExoticTesseract_multiset

/-- The entries of `f17KhajurahoExoticMatrix` form the multiset `{1, 2, ..., 16} ⊂ ZMod 17`. -/
theorem f17KhajurahoExoticMatrix_multiset :
    Finset.univ.val.map (fun p : Fin 4 × Fin 4 ↦ f17KhajurahoExoticMatrix p.1 p.2) =
      (Finset.Icc 1 16).val.map (Nat.cast : ℕ → ZMod 17) := by
  let e : Fin 4 × Fin 4 ≃ (Fin 2 → ZMod 4) :=
    { toFun := fun p ↦ ![((p.1 : ℕ) : ZMod 4), ((p.2 : ℕ) : ZMod 4)]
      invFun := fun q ↦ (⟨(q 0).val, (q 0).val_lt⟩, ⟨(q 1).val, (q 1).val_lt⟩)
      left_inv := fun ⟨i, j⟩ ↦ by fin_cases i <;> fin_cases j <;> rfl
      right_inv := fun q ↦ by funext k; fin_cases k <;> simp }
  have hfun : (fun p : Fin 4 × Fin 4 ↦ f17KhajurahoExoticMatrix p.1 p.2) =
      fun p ↦ f17KhajurahoExoticSquare (e p) := by
    funext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> rfl
  rw [hfun, multiset_map_comp_equiv e f17KhajurahoExoticSquare]
  exact f17KhajurahoExoticSquare_multiset

/-- `f17KhajurahoExoticSquare` is a most-perfect $4 \times 4$ magic square over $\mathbb{F}_{17}$
with magic constant `0`. -/
theorem f17KhajurahoExoticSquare_isMostPerfect :
    IsOrder4MostPerfectWith f17KhajurahoExoticSquare 0 := by
  rw [f17KhajurahoExoticSquare_eq_exoticTesseract]
  change IsOrder4MostPerfectWith
    ((f17ExoticTesseract ∘ khajurahoTesseractIso) ∘ torusToHypercubeIso 2) 0
  rw [isOrder4MostPerfectWith_iff_isFaceMagicWith_and_isAssociativeWith]
  refine ⟨?_, 0, by simp, ?_⟩
  · rw [isFaceMagicWith_iff]
    intro x i j hij
    have hfm := (isFaceMagicWith_iff _ _).mp f17ExoticTesseract_isFaceMagicWith
      (khajurahoTesseractIso x) ((Equiv.addRight (1 : Fin 4)).symm i)
      ((Equiv.addRight (1 : Fin 4)).symm j) ((Equiv.addRight (1 : Fin 4)).symm.injective.ne hij)
    simpa only [Function.comp_apply, khajurahoTesseractIso_flipBit] using hfm
  · rw [isAssociativeWith_iff]
    intro x
    have ha := (isAssociativeWith_iff _ _).mp f17ExoticTesseract_isAssociativeWith
      (khajurahoTesseractIso x)
    simpa only [Function.comp_apply, khajurahoTesseractIso_antipode] using ha

/-- `f17KhajurahoExoticSquare` is not equivalent to `f17StandardTesseract` under any automorphism
of the folded hypercube graph `FQ_4` (via `C_4^2 ≃g Q_4`). -/
theorem f17KhajurahoExoticSquare_not_foldedAut_equiv :
    ¬ ∃ ψ : foldedHypercubeGraph 4 ≃g foldedHypercubeGraph 4,
        f17KhajurahoExoticSquare = f17StandardTesseract ∘ ψ ∘ torusToHypercubeIso 2 := by
  rintro ⟨ψ, hψ⟩
  apply f17ExoticTesseract_not_foldedAut_equiv
  refine ⟨khajurahoTesseractFoldedIso.symm.trans ψ, funext fun x ↦ ?_⟩
  have h1 := congrFun (f17KhajurahoExoticSquare_eq_exoticTesseract.symm.trans hψ)
    ((torusToHypercubeIso 2).symm (khajurahoTesseractFoldedIso.symm x))
  simp only [Function.comp_apply, RelIso.apply_symm_apply] at h1
  have hfold : khajurahoTesseractIso (khajurahoTesseractFoldedIso.symm x) = x :=
    khajurahoTesseractIso.toEquiv.apply_symm_apply x
  rwa [hfold] at h1

/-- `f17KhajurahoExoticSquare` is not equivalent to `f17StandardTesseract` under any automorphism
of the hypercube graph `Q_4` (i.e., by `W(B_4)`). -/
theorem f17KhajurahoExoticSquare_not_hypercubeAut_equiv :
    ¬ ∃ φ : SimpleGraph.hypercubeGraph 4 ≃g SimpleGraph.hypercubeGraph 4,
        f17KhajurahoExoticSquare = f17StandardTesseract ∘ φ ∘ torusToHypercubeIso 2 := by
  rintro ⟨φ, hφ⟩
  apply f17ExoticTesseract_not_hypercubeAut_equiv
  refine ⟨khajurahoTesseractIso.symm.trans φ, funext fun x ↦ ?_⟩
  have h1 := congrFun (f17KhajurahoExoticSquare_eq_exoticTesseract.symm.trans hφ)
    ((torusToHypercubeIso 2).symm (khajurahoTesseractIso.symm x))
  simpa [Function.comp_apply] using h1

/-- `f17KhajurahoExoticSquare` does not lie in the `W(B_4)`-orbit of `f17StandardTesseract`. -/
theorem f17KhajurahoExoticSquare_not_hyperoctahedral_equiv :
    ¬ ∃ g : Hyperoctahedral 4,
        f17KhajurahoExoticSquare =
          f17StandardTesseract ∘ hyperoctahedralToHypercubeAut 4 g ∘ torusToHypercubeIso 2 :=
  fun ⟨_, hg⟩ ↦ f17KhajurahoExoticSquare_not_hypercubeAut_equiv ⟨_, hg⟩

/-- `f17KhajurahoExoticSquare` does not lie in the `Aut_graph(C_4 × C_4)`-orbit of the Khajuraho
magic square reduced modulo `17`. -/
theorem f17KhajurahoExoticSquare_not_torusAut_khajuraho_equiv :
    ¬ ∃ φ : torusGridGraph 2 ≃g torusGridGraph 2,
        f17KhajurahoExoticSquare = fun p ↦ (khajurahoSquare (φ p) : ZMod 17) := by
  rintro ⟨φ, hφ⟩
  obtain ⟨g, hg⟩ := f17StandardSquare_in_khajuraho_orbit
  apply f17KhajurahoExoticSquare_not_hypercubeAut_equiv
  let ψ : SimpleGraph.hypercubeGraph 4 ≃g SimpleGraph.hypercubeGraph 4 :=
    ((torusToHypercubeIso 2).symm.trans φ).trans (torusToHypercubeIso 2)
  refine ⟨ψ.trans (hyperoctahedralToHypercubeAut 4 g), funext fun p ↦ ?_⟩
  have h1 := congrFun hφ p
  have h2 := congrFun hg (φ p)
  simpa [Function.comp_apply, ψ] using h1.trans h2

end Papers.arxiv_2609_26762
