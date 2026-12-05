module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Gao, Oleg Pikhurko, Mingyuan Rong,
   Shumin Sun, "Rational codegree Turán density of hypergraphs", arXiv:2601.00758,
   https://arxiv.org/abs/2601.00758. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_00758.MubayiZhaoSubsampling

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Basic

/-!
# Realizing Every Rational Number in `[0, 1)` as a Codegree Turán Density

Formalization of Section 2 (`thm:rational`, `cl: upper`, `cl: lower`) of Jun Gao, Oleg Pikhurko,
Mingyuan Rong, and Shumin Sun, *Rational codegree Turán density of hypergraphs*
(`arXiv:2601.00758`), under standard Lean axioms:

1. **Arithmetic and threshold helpers**: Bézout representation in `ℕ` (`exists_bezout_nat`),
   the cubic threshold lower bound `four_mul_cube_mul_le_subLargeCodegreeThreshold` guaranteeing
   `(k - 1) * a ≤ δ * m`, and greedy distinct selection (`greedy_distinct_choice`).
2. **Cyclically ordered extremal hypergraph `G_{a,b,n}` (`main.tex:289-322`)**:
   `cyclicallyOrderedExtremal`, its single-part neighborhood characterization
   (`mem_neighborhood_cyclicallyOrderedExtremal_of_part`), and its minimum codegree bound
   (`le_minCodegree_cyclicallyOrderedExtremal`).
3. **Extension family and upper/lower claims**: `rationalDensityFamily`,
   `rational_density_upper_claim` (`cl: upper`), and `rational_density_lower_claim` (`cl: lower`).
4. **Main theorem (`thm:rational`, `main.tex:193-195`)**: `rational_codegree_density_realizable`.

## Main declarations

- `Papers.arxiv_2601_00758.four_mul_cube_mul_le_subLargeCodegreeThreshold`
- `Papers.arxiv_2601_00758.cyclicallyOrderedExtremal`
- `Papers.arxiv_2601_00758.mem_neighborhood_cyclicallyOrderedExtremal_of_part`
- `Papers.arxiv_2601_00758.le_minCodegree_cyclicallyOrderedExtremal`
- `Papers.arxiv_2601_00758.rationalDensityFamily`
- `Papers.arxiv_2601_00758.rational_density_upper_claim`
- `Papers.arxiv_2601_00758.rational_density_lower_claim`
- `Papers.arxiv_2601_00758.rational_codegree_density_realizable`

## Source correspondence

All references are to `main.tex` (`arXiv:2601.00758`):

- Construction `G_{a,b,n}` (`main.tex:289-322`): `cyclicallyOrderedExtremal`,
  `mem_neighborhood_cyclicallyOrderedExtremal_of_part`, `le_minCodegree_cyclicallyOrderedExtremal`.
- Claim `cl: upper` (`main.tex:285-287`, `326-372`): `rational_density_upper_claim`.
- Claim `cl: lower` (`main.tex:375-431`): `rational_density_lower_claim`.
- Theorem `thm:rational` (`main.tex:193-195`, `278-283`, `432`):
  `rational_codegree_density_realizable`.

## Formalization Notes

None.
-/

public section

open Finset Filter TauCeti.UniformHypergraph

namespace Papers.arxiv_2601_00758

/-! ### 1. Arithmetic, Threshold, and Greedy Selection Helpers -/

section Helpers

private lemma add_mod_ne_self_of_pos_of_lt {a i t : ℕ} (hi : i < a) (ht1 : 1 ≤ t)
    (hta : t < a) : (i + t) % a ≠ i := by
  by_cases hsum : i + t < a
  · rw [Nat.mod_eq_of_lt hsum]; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega

private lemma add_mod_injOn {a c : ℕ} (ha : 0 < a) {s : Set ℕ}
    (hs : ∀ x ∈ s, ∀ y ∈ s, x ≤ y → y - x < a) :
    Set.InjOn (fun x ↦ (c + x) % a) s := by
  have aux : ∀ x ∈ s, ∀ y ∈ s, x ≤ y → (c + x) % a = (c + y) % a → x = y := by
    intro x hx y hy hle hEq; by_contra hne
    exact add_mod_ne_self_of_pos_of_lt (Nat.mod_lt (c + x) ha) (by omega) (hs x hx y hy hle)
      (by rw [Nat.mod_add_mod, show c + x + (y - x) = c + y by omega, hEq])
  intro x hx y hy hEq
  exact (le_total x y).elim (fun h ↦ aux x hx y hy h hEq) fun h ↦ (aux y hy x hx h hEq.symm).symm

private lemma sub_mod_injOn {a c : ℕ} (ha : 0 < a) {s : Set ℕ}
    (hs : ∀ x ∈ s, x ≤ c) (hs2 : ∀ x ∈ s, ∀ y ∈ s, x ≤ y → y - x < a) :
    Set.InjOn (fun x ↦ (c - x) % a) s := by
  have aux : ∀ x ∈ s, ∀ y ∈ s, x ≤ y → (c - x) % a = (c - y) % a → x = y := by
    intro x hx y hy hle hEq; by_contra hne
    have hyc := hs y hy
    exact add_mod_ne_self_of_pos_of_lt (Nat.mod_lt (c - y) ha) (by omega) (hs2 x hx y hy hle)
      (by rw [Nat.mod_add_mod, show c - y + (y - x) = c - x by omega, hEq])
  intro x hx y hy hEq
  exact (le_total x y).elim (fun h ↦ aux x hx y hy h hEq) fun h ↦ (aux y hy x hx h hEq.symm).symm

private lemma exists_bezout_nat {a b : ℕ} (hb : 0 < b) (hba : b < a) (hcop : Nat.Coprime b a) :
    ∃ y z : ℕ, 1 ≤ y ∧ y ≤ a ∧ z < b ∧ b * y = a * z + 1 := by
  have ha : 1 < a := by omega
  let f : Fin a → Fin a := fun y ↦ ⟨(b * y.val) % a, Nat.mod_lt _ (by omega)⟩
  have aux : ∀ y₁ y₂ : Fin a,
      y₁.val ≤ y₂.val → (b * y₁.val) % a = (b * y₂.val) % a → y₁ = y₂ :=
    fun y₁ y₂ hle hmod ↦ by
      have hdvd : a ∣ b * (y₂.val - y₁.val) := by
        rw [Nat.mul_sub]; exact (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left b hle)).mp hmod
      have hz := Nat.eq_zero_of_dvd_of_lt (hcop.symm.dvd_of_dvd_mul_left hdvd) (by omega)
      exact Fin.ext (by omega)
  have hinj : Function.Injective f := fun y₁ y₂ hEq ↦
    (le_total y₁.val y₂.val).elim (fun h ↦ aux y₁ y₂ h (congrArg Fin.val hEq))
      fun h ↦ (aux y₂ y₁ h (congrArg Fin.val hEq).symm).symm
  obtain ⟨y₀, hy₀⟩ := (Finite.injective_iff_bijective.mp hinj).2 ⟨1, ha⟩
  have hmod1 : (b * y₀.val) % a = 1 := congrArg Fin.val hy₀
  have hy0_pos : 1 ≤ y₀.val := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hmod1
  have hdiv := Nat.div_add_mod (b * y₀.val) a
  rw [hmod1] at hdiv
  refine ⟨y₀.val, (b * y₀.val) / a, hy0_pos, y₀.isLt.le, ?_, hdiv.symm⟩
  have hba_lt : b * y₀.val < a * b :=
    (Nat.mul_lt_mul_of_pos_left y₀.isLt hb).trans_eq (mul_comm b a)
  exact Nat.lt_of_mul_lt_mul_left (by omega : a * ((b * y₀.val) / a) < a * b)

private lemma descFactorial_eq_prod_range (n r : ℕ) :
    n.descFactorial r = ∏ i ∈ range r, (n - i) := by
  induction r with
  | zero => simp
  | succ r ih => rw [Nat.descFactorial_succ, prod_range_succ, ih, mul_comm]

private lemma mul_pow_le_choose_mul (c r : ℕ) (hc : 1 ≤ c) :
    c ^ r ≤ (c * r).choose r := by
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.factorial_pos r)
  calc c ^ r * r.factorial
      = (∏ _i ∈ range r, c) * (∏ i ∈ range r, (r - i)) := by
          rw [prod_const, card_range, ← Nat.descFactorial_self r, descFactorial_eq_prod_range]
    _ = ∏ i ∈ range r, c * (r - i) := by rw [← prod_mul_distrib]
    _ ≤ ∏ i ∈ range r, (c * r - i) := Finset.prod_le_prod fun i _ ↦ by
          rw [Nat.mul_sub]
          exact Nat.sub_le_sub_left (Nat.le_mul_of_pos_left i hc) (c * r)
    _ = (c * r).descFactorial r := (descFactorial_eq_prod_range (c * r) r).symm
    _ = (c * r).choose r * r.factorial := by
          rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]

/-- For `3 ≤ k` and `2 ≤ a`, `subLargeCodegreeThreshold k (1 / (4a²)) ≥ 4a³(k - 1)`,
guaranteeing `(k - 1) * a ≤ δ * m` when `m = max (4a²(k - 1)) M(δ)`. -/
theorem four_mul_cube_mul_le_subLargeCodegreeThreshold {k a : ℕ} (hk : 3 ≤ k) (ha : 2 ≤ a) :
    4 * a ^ 3 * (k - 1) ≤ subLargeCodegreeThreshold k (1 / (4 * (a : ℝ) ^ 2)) := by
  let δ : ℝ := 1 / (4 * (a : ℝ) ^ 2)
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  by_contra hlt
  have hspec := (subLargeCodegreeThreshold_spec hδ (le_of_not_ge hlt)).2
  let m : ℕ := 4 * a ^ 3 * (k - 1)
  have hc_ge : 32 ≤ 4 * a ^ 3 := by
    have : 8 ≤ a ^ 3 := (by norm_num : 8 ≤ 2 ^ 3).trans (Nat.pow_le_pow_left ha 3); omega
  have hch_real : (32 : ℝ) ^ (k - 1) ≤ (m.choose (k - 1) : ℝ) := by
    exact_mod_cast (Nat.pow_le_pow_left hc_ge (k - 1)).trans
      (mul_pow_le_choose_mul (4 * a ^ 3) (k - 1) (by omega))
  have hk_sub_nn : (0 : ℝ) ≤ (k : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ k))
  have hm_sub_le : (m : ℝ) - (k : ℝ) + 1 ≤ 4 * (a : ℝ) ^ 3 * ((k : ℝ) - 1) := by
    have hm_eq : (m : ℝ) = 4 * (a : ℝ) ^ 3 * ((k : ℝ) - 1) := by
      dsimp only [m]; push_cast; rw [Nat.cast_sub (by omega), Nat.cast_one]
    linarith
  have harg_le : δ ^ 2 * ((m : ℝ) - (k : ℝ) + 1) / 12 ≤ (k : ℝ) - 1 := by
    have h1 : δ ^ 2 * ((m : ℝ) - (k : ℝ) + 1) / 12 ≤
        δ ^ 2 * (4 * (a : ℝ) ^ 3 * ((k : ℝ) - 1)) / 12 := by gcongr
    have h2 : δ ^ 2 * (4 * (a : ℝ) ^ 3 * ((k : ℝ) - 1)) / 12 = ((k : ℝ) - 1) / (48 * (a : ℝ)) := by
      dsimp only [δ]; field_simp [ha_pos.ne']; ring
    have ha48 : 1 ≤ 48 * (a : ℝ) := by linarith [show (2 : ℝ) ≤ (a : ℝ) by exact_mod_cast ha]
    exact h1.trans (h2 ▸ div_le_self hk_sub_nn ha48)
  have hexp_ge : (1 / 3 : ℝ) ^ (k - 1) ≤ Real.exp (-δ ^ 2 * ((m : ℝ) - (k : ℝ) + 1) / 12) := by
    have hexp1 : Real.exp (-((k : ℝ) - 1)) ≤
        Real.exp (-δ ^ 2 * ((m : ℝ) - (k : ℝ) + 1) / 12) := Real.exp_le_exp.mpr (by linarith)
    have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hexp_nat : Real.exp ((k - 1 : ℕ) : ℝ) = Real.exp 1 ^ (k - 1) := by
      rw [← Real.exp_nat_mul]; simp
    have hexp_eq : Real.exp (-((k : ℝ) - 1)) = (Real.exp 1)⁻¹ ^ (k - 1) := by
      rw [← hk1, Real.exp_neg, hexp_nat, inv_pow]
    have hinv_le : (1 / 3 : ℝ) ≤ (Real.exp 1)⁻¹ := by
      rw [one_div]; exact (inv_le_inv₀ (by norm_num) (Real.exp_pos 1)).mpr Real.exp_one_lt_three.le
    exact (pow_le_pow_left₀ (by norm_num) hinv_le (k - 1)).trans (hexp_eq ▸ hexp1)
  have hprod_ge : (1 : ℝ) ≤
      (m.choose (k - 1) : ℝ) * Real.exp (-δ ^ 2 * ((m : ℝ) - (k : ℝ) + 1) / 12) := calc
    (1 : ℝ) ≤ (32 / 3 : ℝ) ^ (k - 1) := one_le_pow₀ (by norm_num)
    _ = (32 : ℝ) ^ (k - 1) * (1 / 3 : ℝ) ^ (k - 1) := by rw [← mul_pow]; norm_num
    _ ≤ (m.choose (k - 1) : ℝ) * Real.exp (-δ ^ 2 * ((m : ℝ) - (k : ℝ) + 1) / 12) :=
          mul_le_mul hch_real hexp_ge (by positivity) (by positivity)
  change (m.choose (k - 1) : ℝ) * Real.exp (-δ ^ 2 * ((m : ℝ) - (k : ℝ) + 1) / 12) ≤ 1 / 2
    at hspec
  linarith

private lemma greedy_distinct_choice_aux {α : Type*} {r : ℕ}
    (A : Fin r → Finset α) (hA : ∀ i : Fin r, r ≤ #(A i)) :
    ∀ t : ℕ, (ht : t ≤ r) →
      ∃ f : Fin t → α, Function.Injective f ∧ ∀ i : Fin t, f i ∈ A ⟨i.val, by omega⟩ := by
  classical
  intro t
  induction t with
  | zero => intro _; exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ t ih =>
      intro ht
      obtain ⟨f, hfinj, hfmem⟩ := ih (by omega)
      let used : Finset α := (univ : Finset (Fin t)).image f
      have hcard_used : #used ≤ t := card_image_le.trans_eq (by simp)
      have hne : (A ⟨t, ht⟩ \ used).Nonempty := by
        rw [← card_pos]
        have := card_le_card (inter_subset_right : A ⟨t, ht⟩ ∩ used ⊆ used)
        have := card_sdiff_add_card_inter (A ⟨t, ht⟩) used
        have := hA ⟨t, ht⟩; omega
      rcases hne with ⟨x, hx⟩
      rcases Finset.mem_sdiff.mp hx with ⟨hx_t, hx_used⟩
      let g : Fin (t + 1) → α := fun i ↦ if h : i.val < t then f ⟨i.val, h⟩ else x
      refine ⟨g, fun i j hEq ↦ ?_, fun i ↦ ?_⟩
      · dsimp only [g] at hEq
        by_cases hi : i.val < t <;> by_cases hj : j.val < t
        · rw [dite_eq_left hi, dite_eq_left hj] at hEq
          exact Fin.ext (congrArg (Fin.val : Fin t → ℕ) (hfinj hEq))
        · rw [dite_eq_left hi, dite_eq_right hj] at hEq
          exact absurd (hEq ▸ mem_image_of_mem f (mem_univ (⟨i.val, hi⟩ : Fin t))) hx_used
        · rw [dite_eq_right hi, dite_eq_left hj] at hEq
          exact absurd (hEq.symm ▸ mem_image_of_mem f (mem_univ (⟨j.val, hj⟩ : Fin t))) hx_used
        · exact Fin.ext (by omega)
      · dsimp only [g]
        by_cases hi : i.val < t
        · rw [dite_eq_left hi]; exact hfmem ⟨i.val, hi⟩
        · rw [dite_eq_right hi]
          have hit : i.val = t := by omega
          simpa [hit] using hx_t

private lemma greedy_distinct_choice {ι α : Type*} [Fintype ι]
    (A : ι → Finset α) (hA : ∀ i : ι, Fintype.card ι ≤ #(A i)) :
    ∃ f : ι → α, Function.Injective f ∧ ∀ i : ι, f i ∈ A i := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  obtain ⟨g, hginj, hgmem⟩ :=
    greedy_distinct_choice_aux (fun j ↦ A (e j)) (fun j ↦ hA (e j)) (Fintype.card ι) le_rfl
  exact ⟨fun i ↦ g (e.symm i), hginj.comp e.symm.injective, fun i ↦ by simpa using hgmem (e.symm i)⟩

end Helpers

/-! ### 2. Construction `G_{a,b,n}` (`main.tex:289-322`) -/

section ExtremalConstruction

/-- The `k`-uniform hypergraph `G_{a,b,n}` on `Fin n` (`main.tex:289-307`), partitioning `Fin n`
into `a` residue classes `V_i = {v | v.val % a = i}` and including:
1. edges with `k - 1` vertices in `V_i` and `1` vertex in `V_{(i + t) % a}` (`1 ≤ t ≤ b`),
2. edges meeting at least `3` parts, and
3. edges meeting exactly `2` parts with at least `2` vertices in each. -/
def cyclicallyOrderedExtremal (k a b n : ℕ) : TauCeti.UniformHypergraph k (Fin n) where
  edges :=
    ((univ : Finset (Fin n)).powersetCard k).filter fun e ↦
      (∃ i : Fin a, ∃ t ∈ Finset.Icc 1 b,
        #(e.filter fun v : Fin n ↦ v.val % a = i.val) = k - 1 ∧
        #(e.filter fun v : Fin n ↦ v.val % a = (i.val + t) % a) = 1) ∨
      3 ≤ #(e.image fun v : Fin n ↦ v.val % a) ∨
      (#(e.image fun v : Fin n ↦ v.val % a) = 2 ∧
        ∀ i ∈ e.image fun v : Fin n ↦ v.val % a,
          2 ≤ #(e.filter fun v : Fin n ↦ v.val % a = i))
  edge_card _ he := (mem_powersetCard.mp (mem_filter.mp he).1).2

/-- Definitional unfolding of `cyclicallyOrderedExtremal`. -/
lemma cyclicallyOrderedExtremal_def (k a b n : ℕ) :
    (cyclicallyOrderedExtremal k a b n).edges =
      (((univ : Finset (Fin n)).powersetCard k).filter fun e ↦
        (∃ i : Fin a, ∃ t ∈ Finset.Icc 1 b,
          #(e.filter fun v : Fin n ↦ v.val % a = i.val) = k - 1 ∧
          #(e.filter fun v : Fin n ↦ v.val % a = (i.val + t) % a) = 1) ∨
        3 ≤ #(e.image fun v : Fin n ↦ v.val % a) ∨
        (#(e.image fun v : Fin n ↦ v.val % a) = 2 ∧
          ∀ i ∈ e.image fun v : Fin n ↦ v.val % a,
            2 ≤ #(e.filter fun v : Fin n ↦ v.val % a = i))) := by
  rfl

/-- Membership characterization for edges of `cyclicallyOrderedExtremal`. -/
@[simp, grind =] lemma mem_edges_cyclicallyOrderedExtremal_iff {k a b n : ℕ}
    {e : Finset (Fin n)} :
    e ∈ (cyclicallyOrderedExtremal k a b n).edges ↔
      #e = k ∧
        ((∃ i : Fin a, ∃ t ∈ Finset.Icc 1 b,
          #(e.filter fun v : Fin n ↦ v.val % a = i.val) = k - 1 ∧
          #(e.filter fun v : Fin n ↦ v.val % a = (i.val + t) % a) = 1) ∨
        3 ≤ #(e.image fun v : Fin n ↦ v.val % a) ∨
        (#(e.image fun v : Fin n ↦ v.val % a) = 2 ∧
          ∀ i ∈ e.image fun v : Fin n ↦ v.val % a,
            2 ≤ #(e.filter fun v : Fin n ↦ v.val % a = i))) := by
  rw [cyclicallyOrderedExtremal_def, mem_filter, mem_powersetCard]
  exact ⟨fun ⟨⟨_, hcard⟩, h⟩ ↦ ⟨hcard, h⟩, fun ⟨hcard, h⟩ ↦ ⟨⟨subset_univ e, hcard⟩, h⟩⟩

/-- Neighborhood characterization in `G_{a,b,n}` for a `(k - 1)`-subset `S ⊆ V_i`
(`main.tex:351`). -/
theorem mem_neighborhood_cyclicallyOrderedExtremal_of_part {k a b n : ℕ} (hk : 3 ≤ k)
    (hba : b < a) {S : Finset (Fin n)} (hS : #S = k - 1) (i : Fin a)
    (hSi : ∀ u ∈ S, u.val % a = i.val) (v : Fin n) :
    v ∈ (cyclicallyOrderedExtremal k a b n).neighborhood S ↔
      ∃ t ∈ Finset.Icc 1 b, v.val % a = (i.val + t) % a := by
  rw [(cyclicallyOrderedExtremal k a b n).mem_neighborhood_iff_insert (by omega) hS]
  have hflt_i_of_ne : v.val % a ≠ i.val →
      (insert v S).filter (fun u : Fin n ↦ u.val % a = i.val) = S := fun hne ↦ by
    ext u; simp only [mem_filter, mem_insert]
    exact ⟨fun ⟨h, hui⟩ ↦ h.elim (fun heq ↦ absurd (heq ▸ hui) hne) id,
      fun huS ↦ ⟨Or.inr huS, hSi u huS⟩⟩
  constructor
  · rintro ⟨_, he⟩
    rcases mem_edges_cyclicallyOrderedExtremal_iff.mp he with ⟨_, htype⟩
    by_cases hvi : v.val % a = i.val
    · have himg_sub : (insert v S).image (fun u : Fin n ↦ u.val % a) ⊆ {i.val} := fun p hp ↦ by
        rcases mem_image.mp hp with ⟨u, hu, rfl⟩
        rcases mem_insert.mp hu with rfl | huS <;> [simp [hvi]; simp [hSi u huS]]
      have himg_card : #((insert v S).image fun u : Fin n ↦ u.val % a) ≤ 1 :=
        (card_le_card himg_sub).trans_eq (card_singleton i.val)
      rcases htype with ⟨i', t, ht, hkm1, h1⟩ | h3 | ⟨h2, _⟩
      · obtain ⟨u₁, hu₁⟩ := Finset.card_pos.mp
          (by omega : 0 < #((insert v S).filter fun u : Fin n ↦ u.val % a = i'.val))
        obtain ⟨u₂, hu₂⟩ := Finset.card_pos.mp
          (by omega : 0 < #((insert v S).filter fun u : Fin n ↦ u.val % a = (i'.val + t) % a))
        have hm₁ := mem_singleton.mp (himg_sub (mem_image_of_mem _ (mem_filter.mp hu₁).1))
        have hm₂ := mem_singleton.mp (himg_sub (mem_image_of_mem _ (mem_filter.mp hu₂).1))
        have htb : t ≤ b := (mem_Icc.mp ht).2
        exact absurd (by rw [← (mem_filter.mp hu₂).2, ← (mem_filter.mp hu₁).2, hm₁, hm₂])
          (add_mod_ne_self_of_pos_of_lt i'.isLt (mem_Icc.mp ht).1 (by omega))
      · omega
      · omega
    · have hflt_i := hflt_i_of_ne hvi
      have hflt_v : (insert v S).filter (fun u : Fin n ↦ u.val % a = v.val % a) = {v} := by
        ext u; simp only [mem_filter, mem_insert, mem_singleton]
        exact ⟨fun ⟨h, huv⟩ ↦ h.elim id (fun huS ↦ absurd (huv.symm.trans (hSi u huS)) hvi),
          fun heq ↦ ⟨Or.inl heq, heq ▸ rfl⟩⟩
      have hflt_other : ∀ p : ℕ, p ≠ i.val → p ≠ v.val % a →
          (insert v S).filter (fun u : Fin n ↦ u.val % a = p) = ∅ := fun p hpi hpv ↦ by
        ext u; simp only [mem_filter, mem_insert, notMem_empty, iff_false, not_and]
        rintro (rfl | huS) <;> [exact hpv.symm; exact (hSi u huS ▸ hpi).symm]
      have himg_eq : (insert v S).image (fun u : Fin n ↦ u.val % a) = {i.val, v.val % a} := by
        ext p; simp only [mem_image, mem_insert, mem_singleton]
        refine ⟨fun ⟨u, hu, hp⟩ ↦ hu.elim (fun h ↦ Or.inr (h ▸ hp.symm))
            (fun h ↦ Or.inl (hp ▸ hSi u h)), ?_⟩
        rintro (rfl | rfl)
        · have hSpos : 0 < #S := by
            rw [hS]; exact Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le (by norm_num) hk)
          obtain ⟨u, huS⟩ := Finset.card_pos.mp hSpos
          exact ⟨u, Or.inr huS, hSi u huS⟩
        · exact ⟨v, Or.inl rfl, rfl⟩
      rcases htype with ⟨i', t, ht, hkm1, h1⟩ | h3 | ⟨_, hall⟩
      · have hi'_eq : i'.val = i.val := by
          by_contra hne; by_cases hnv : i'.val = v.val % a
          · rw [hnv, hflt_v, card_singleton] at hkm1; omega
          · rw [hflt_other i'.val hne hnv, card_empty] at hkm1; omega
        have hmod_eq : (i'.val + t) % a = v.val % a := by
          by_contra hne; by_cases hni : (i'.val + t) % a = i.val
          · rw [hni, hflt_i, hS] at h1; omega
          · rw [hflt_other _ hni hne, card_empty] at h1; omega
        exact ⟨t, ht, by rw [← hmod_eq, hi'_eq]⟩
      · have : #((insert v S).image fun u : Fin n ↦ u.val % a) ≤ 2 := by
          rw [himg_eq]; exact Finset.card_le_two
        omega
      · have hge2 := hall (v.val % a) (by rw [himg_eq]; simp)
        rw [hflt_v, card_singleton] at hge2; omega
  · rintro ⟨t, ht, hvt⟩
    have htmem := mem_Icc.mp ht
    have hne : v.val % a ≠ i.val := hvt ▸ add_mod_ne_self_of_pos_of_lt i.isLt htmem.1 (by omega)
    have hvS : v ∉ S := fun hv ↦ hne (hSi v hv)
    refine ⟨hvS, mem_edges_cyclicallyOrderedExtremal_iff.mpr ⟨?_, Or.inl ⟨i, t, ht, ?_, ?_⟩⟩⟩
    · rw [card_insert_of_notMem hvS, hS]; omega
    · rw [hflt_i_of_ne hne, hS]
    · have hflt : (insert v S).filter (fun u : Fin n ↦ u.val % a = (i.val + t) % a) = {v} := by
        ext u; simp only [mem_filter, mem_insert, mem_singleton]
        refine ⟨fun ⟨h, huv⟩ ↦ h.elim id (fun huS ↦ ?_), fun heq ↦ ⟨Or.inl heq, heq ▸ hvt⟩⟩
        exact absurd (huv.symm.trans (hSi u huS))
          (add_mod_ne_self_of_pos_of_lt i.isLt htmem.1 (by omega))
      rw [hflt, card_singleton]

private lemma card_mod_part_ge {a : ℕ} (ha : 0 < a) (n j : ℕ) (hj : j < a) :
    n / a ≤ #((univ : Finset (Fin n)).filter fun v ↦ v.val % a = j) := by
  let f : Fin (n / a) → Fin n := fun q ↦ ⟨q.val * a + j, by
    have h1 : q.val * a + a ≤ (n / a) * a := by
      simpa [Nat.succ_mul] using Nat.mul_le_mul_right a q.isLt
    have h2 : (n / a) * a ≤ n := Nat.div_mul_le_self n a
    omega⟩
  have hinj : Function.Injective f := fun q₁ q₂ hEq ↦ by
    have hval := congrArg Fin.val hEq; dsimp only [f] at hval
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right ha (by omega))
  calc n / a = #((univ : Finset (Fin (n / a))).image f) := by
          rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
    _ ≤ #((univ : Finset (Fin n)).filter (·.val % a = j)) := by
          refine card_le_card fun v hv ↦ ?_
          rcases mem_image.mp hv with ⟨q, _, rfl⟩
          refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          change (q.val * a + j) % a = j
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]

private lemma card_biUnion_mod_parts_ge {a : ℕ} (ha : 0 < a) (n : ℕ) (parts : Finset ℕ)
    (hparts : ∀ j ∈ parts, j < a) :
    #parts * (n / a) ≤
      #(parts.biUnion fun j ↦ (univ : Finset (Fin n)).filter (·.val % a = j)) := by
  have hdisj : Set.PairwiseDisjoint (parts : Set ℕ)
      fun j ↦ (univ : Finset (Fin n)).filter (·.val % a = j) := fun _ _ _ _ hne ↦
    Finset.disjoint_left.mpr fun _ hv₁ hv₂ ↦
      hne ((mem_filter.mp hv₁).2.symm.trans (mem_filter.mp hv₂).2)
  rw [card_biUnion hdisj]
  calc #parts * (n / a) = ∑ _j ∈ parts, (n / a) := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ j ∈ parts, #((univ : Finset (Fin n)).filter (·.val % a = j)) :=
          sum_le_sum fun j hj ↦ card_mod_part_ge ha n j (hparts j hj)

private lemma sub_le_cyclicallyOrderedExtremal_codegree {k a b n : ℕ} (hk : 3 ≤ k)
    (hba : b < a) {S : Finset (Fin n)} (hS : #S = k - 1) :
    b * (n / a) ≤ (cyclicallyOrderedExtremal k a b n).codegree S ∨
      n - (k - 1) ≤ (cyclicallyOrderedExtremal k a b n).codegree S := by
  have ha : 0 < a := by omega
  rw [← (cyclicallyOrderedExtremal k a b n).card_neighborhood_eq_codegree (by omega) hS]
  let P_S : Finset ℕ := S.image fun u : Fin n ↦ u.val % a
  have hP_pos : 1 ≤ #P_S := by
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < #S)
    exact Finset.card_pos.mpr ⟨u.val % a, mem_image_of_mem _ hu⟩
  have hfull_of_sub : ((univ : Finset (Fin n)) \ S ⊆
      (cyclicallyOrderedExtremal k a b n).neighborhood S) →
      n - (k - 1) ≤ #((cyclicallyOrderedExtremal k a b n).neighborhood S) := fun hsub ↦ by
    calc n - (k - 1) = #((univ : Finset (Fin n)) \ S) := by
          rw [card_sdiff_of_subset (subset_univ S), card_univ, Fintype.card_fin, hS]
      _ ≤ #((cyclicallyOrderedExtremal k a b n).neighborhood S) := card_le_card hsub
  by_cases hP1 : #P_S = 1
  · left
    rcases Finset.card_eq_one.mp hP1 with ⟨i₀, hi₀⟩
    obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by omega : 0 < #S)
    have hSi : ∀ u ∈ S, u.val % a = i₀ := fun u hu ↦
      mem_singleton.mp (hi₀ ▸ mem_image_of_mem (fun u : Fin n ↦ u.val % a) hu)
    let i : Fin a := ⟨i₀, (hSi u₀ hu₀) ▸ Nat.mod_lt u₀.val ha⟩
    let parts : Finset ℕ := (Finset.Icc 1 b).image fun t ↦ (i.val + t) % a
    have hparts_inj : Set.InjOn (fun t ↦ (i.val + t) % a) (Finset.Icc 1 b : Set ℕ) :=
      add_mod_injOn ha fun _ hx _ hy _ ↦ by
        have := mem_Icc.mp (mem_coe.mp hx); have := mem_Icc.mp (mem_coe.mp hy); omega
    have hparts_card : #parts = b := by rw [card_image_of_injOn hparts_inj, Nat.card_Icc]; omega
    have hsub : parts.biUnion (fun j ↦ (univ : Finset (Fin n)).filter (·.val % a = j)) ⊆
        (cyclicallyOrderedExtremal k a b n).neighborhood S := fun v hv ↦ by
      rcases mem_biUnion.mp hv with ⟨j, hj, hvj⟩
      rcases mem_image.mp hj with ⟨t, ht, rfl⟩
      exact (mem_neighborhood_cyclicallyOrderedExtremal_of_part hk hba hS i hSi v).mpr
        ⟨t, ht, (mem_filter.mp hvj).2⟩
    calc b * (n / a) = #parts * (n / a) := by rw [hparts_card]
      _ ≤ #(parts.biUnion fun j ↦ (univ : Finset (Fin n)).filter (·.val % a = j)) :=
            card_biUnion_mod_parts_ge ha n parts fun j hj ↦ by
              rcases mem_image.mp hj with ⟨t, _, rfl⟩; exact Nat.mod_lt _ ha
      _ ≤ #((cyclicallyOrderedExtremal k a b n).neighborhood S) := card_le_card hsub
  · by_cases hP3 : 3 ≤ #P_S
    · right; refine hfull_of_sub fun v hv ↦ ?_
      have hvS : v ∉ S := (Finset.mem_sdiff.mp hv).2
      rw [(cyclicallyOrderedExtremal k a b n).mem_neighborhood_iff_insert (by omega) hS]
      refine ⟨hvS, mem_edges_cyclicallyOrderedExtremal_iff.mpr ⟨?_, Or.inr (Or.inl ?_)⟩⟩
      · rw [card_insert_of_notMem hvS, hS]; omega
      · exact hP3.trans (card_le_card fun p hp ↦ by
          rcases mem_image.mp hp with ⟨u, hu, rfl⟩; exact mem_image_of_mem _ (mem_insert_of_mem hu))
    · have hP2 : #P_S = 2 := by omega
      by_cases hb_eq : b = a - 1
      · right; refine hfull_of_sub fun v hv ↦ ?_
        have hvS : v ∉ S := (Finset.mem_sdiff.mp hv).2
        rw [(cyclicallyOrderedExtremal k a b n).mem_neighborhood_iff_insert (by omega) hS]
        refine ⟨hvS, mem_edges_cyclicallyOrderedExtremal_iff.mpr ⟨?_, ?_⟩⟩
        · rw [card_insert_of_notMem hvS, hS]; omega
        · by_cases hvP : v.val % a ∈ P_S
          · have himg : (insert v S).image (fun u : Fin n ↦ u.val % a) = P_S := by
              ext p; simp only [mem_image, mem_insert]
              refine ⟨fun ⟨u, hu, hp⟩ ↦ hu.elim (fun h ↦ by rw [← hp, h]; exact hvP)
                  (fun h ↦ mem_image.mpr ⟨u, h, hp⟩),
                fun hp ↦ by rcases mem_image.mp hp with ⟨u, hu, hp⟩; exact ⟨u, Or.inr hu, hp⟩⟩
            let j := v.val % a
            have hj_lt : j < a := Nat.mod_lt v.val ha
            rcases Finset.card_eq_one.mp (by
              rw [card_sdiff_of_subset (singleton_subset_iff.mpr hvP), card_singleton, hP2] :
              #(P_S \ {j}) = 1) with ⟨q, hq⟩
            have hqP : q ∈ P_S := (Finset.mem_sdiff.mp (hq ▸ mem_singleton_self q)).1
            have hqj : q ≠ j := fun hEq ↦
              (Finset.mem_sdiff.mp (hq ▸ mem_singleton_self q)).2 (mem_singleton.mpr hEq)
            have hP_pair : P_S = {j, q} := by
              ext p; simp only [mem_insert, mem_singleton]
              refine ⟨fun hp ↦ by_cases (fun h : p = j ↦ Or.inl h) fun h ↦ Or.inr ?_,
                fun h ↦ h.elim (· ▸ hvP) (· ▸ hqP)⟩
              have : p ∈ P_S \ {j} := Finset.mem_sdiff.mpr ⟨hp, mem_singleton.not.mpr h⟩
              rwa [hq, mem_singleton] at this
            let S_j := S.filter (fun u : Fin n ↦ u.val % a = j)
            let S_q := S.filter (fun u : Fin n ↦ u.val % a = q)
            have hpart : S_j ∪ S_q = S ∧ Disjoint S_j S_q := by
              refine ⟨?_, disjoint_left.mpr fun _ h1 h2 ↦
                hqj ((mem_filter.mp h2).2.symm.trans (mem_filter.mp h1).2)⟩
              ext u; simp only [S_j, S_q, mem_union, mem_filter]
              refine ⟨fun h ↦ h.elim And.left And.left, fun hu ↦ ?_⟩
              have hmem : u.val % a ∈ ({j, q} : Finset ℕ) := by
                rw [← hP_pair]; exact mem_image_of_mem _ hu
              simp only [mem_insert, mem_singleton] at hmem
              exact hmem.elim (fun h ↦ Or.inl ⟨hu, h⟩) (fun h ↦ Or.inr ⟨hu, h⟩)
            have hcard_sum : #S_j + #S_q = k - 1 := by
              rw [← card_union_of_disjoint hpart.2, hpart.1, hS]
            have hSj_pos : 1 ≤ #S_j := by
              rcases mem_image.mp hvP with ⟨u, hu, hu_eq⟩
              exact Finset.card_pos.mpr ⟨u, mem_filter.mpr ⟨hu, hu_eq⟩⟩
            have hSq_pos : 1 ≤ #S_q := by
              rcases mem_image.mp hqP with ⟨u, hu, hu_eq⟩
              exact Finset.card_pos.mpr ⟨u, mem_filter.mpr ⟨hu, hu_eq⟩⟩
            have hflt_j :
                (insert v S).filter (fun u : Fin n ↦ u.val % a = j) = insert v S_j := by
              ext u; simp only [mem_filter, mem_insert, S_j]
              exact ⟨fun ⟨h, hu⟩ ↦ h.elim Or.inl fun hs ↦ Or.inr ⟨hs, hu⟩,
                fun h ↦ h.elim (fun h ↦ ⟨Or.inl h, h ▸ rfl⟩) fun ⟨hs, hu⟩ ↦ ⟨Or.inr hs, hu⟩⟩
            have hflt_q : (insert v S).filter (fun u : Fin n ↦ u.val % a = q) = S_q := by
              ext u; simp only [mem_filter, mem_insert, S_q]
              exact ⟨fun ⟨h, hu⟩ ↦ h.elim (fun heq ↦ absurd (heq ▸ hu).symm hqj)
                  fun hs ↦ ⟨hs, hu⟩, fun ⟨hs, hu⟩ ↦ ⟨Or.inr hs, hu⟩⟩
            have hvSj : v ∉ S_j := fun hv' ↦ hvS (mem_filter.mp hv').1
            by_cases hSq2 : 2 ≤ #S_q
            · refine Or.inr (Or.inr ⟨by rw [himg, hP2], fun p hp ↦ ?_⟩)
              rw [himg, hP_pair, mem_insert, mem_singleton] at hp
              rcases hp with rfl | rfl
              · rw [hflt_j, card_insert_of_notMem hvSj]; omega
              · rw [hflt_q]; exact hSq2
            · have hSq1 : #S_q = 1 := by omega
              rcases mem_image.mp hqP with ⟨u_q, _, huq_eq⟩
              have hq_lt : q < a := huq_eq ▸ Nat.mod_lt u_q.val ha
              let t : ℕ := if j < q then q - j else q + a - j
              have ht_mem : t ∈ Finset.Icc 1 b := by
                rw [mem_Icc]; dsimp only [t]; split_ifs <;> omega
              have hmod_t : (j + t) % a = q := by
                dsimp only [t]; split_ifs
                · rw [show j + (q - j) = q by omega, Nat.mod_eq_of_lt hq_lt]
                · rw [show j + (q + a - j) = q + a by omega, Nat.add_mod_right,
                    Nat.mod_eq_of_lt hq_lt]
              refine Or.inl ⟨⟨j, hj_lt⟩, t, ht_mem, ?_, ?_⟩
              · rw [hflt_j, card_insert_of_notMem hvSj]; omega
              · rw [hmod_t, hflt_q, hSq1]
          · refine Or.inr (Or.inl ?_)
            have himg_eq : (insert v S).image (fun u : Fin n ↦ u.val % a) =
                insert (v.val % a) P_S := by ext p; simp [P_S]
            rw [himg_eq, card_insert_of_notMem hvP, hP2]
      · left
        let parts : Finset ℕ := Finset.range a \ P_S
        have hP_sub : P_S ⊆ Finset.range a := fun p hp ↦ by
          rcases mem_image.mp hp with ⟨u, _, rfl⟩; exact mem_range.mpr (Nat.mod_lt u.val ha)
        have hparts_card : b ≤ #parts := by rw [card_sdiff_of_subset hP_sub, card_range, hP2]; omega
        have hsub : parts.biUnion (fun j ↦ (univ : Finset (Fin n)).filter (·.val % a = j)) ⊆
            (cyclicallyOrderedExtremal k a b n).neighborhood S := fun v hv ↦ by
          rcases mem_biUnion.mp hv with ⟨j, hj, hvj⟩
          have hvP : v.val % a ∉ P_S := (mem_filter.mp hvj).2.symm ▸ (Finset.mem_sdiff.mp hj).2
          have hvS : v ∉ S := fun hv' ↦ hvP (mem_image_of_mem _ hv')
          rw [(cyclicallyOrderedExtremal k a b n).mem_neighborhood_iff_insert (by omega) hS]
          refine ⟨hvS, mem_edges_cyclicallyOrderedExtremal_iff.mpr ⟨?_, Or.inr (Or.inl ?_)⟩⟩
          · rw [card_insert_of_notMem hvS, hS]; omega
          · have himg : (insert v S).image (fun u : Fin n ↦ u.val % a) =
                insert (v.val % a) P_S := by ext p; simp [P_S]
            rw [himg, card_insert_of_notMem hvP, hP2]
        calc b * (n / a) ≤ #parts * (n / a) := Nat.mul_le_mul_right _ hparts_card
          _ ≤ #(parts.biUnion fun j ↦ (univ : Finset (Fin n)).filter (·.val % a = j)) :=
                card_biUnion_mod_parts_ge ha n parts fun j hj ↦
                  mem_range.mp (Finset.mem_sdiff.mp hj).1
          _ ≤ #((cyclicallyOrderedExtremal k a b n).neighborhood S) := card_le_card hsub

/-- Codegree lower bound for `G_{a,b,n}` (`main.tex:309-322`):
`δ_{k-1}(G_{a,b,n}) ≥ (b / a) * n - b - (k - 1)`. -/
theorem le_minCodegree_cyclicallyOrderedExtremal {k a b n : ℕ} (hk : 3 ≤ k) (hba : b < a) :
    ((b : ℝ) / (a : ℝ)) * (n : ℝ) - (b : ℝ) - ((k : ℝ) - 1) ≤
      ((cyclicallyOrderedExtremal k a b n).minCodegree : ℝ) := by
  have ha : 0 < a := by omega
  have ha_real : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have hbn_le : ((b : ℝ) / (a : ℝ)) * (n : ℝ) ≤ (n : ℝ) :=
    mul_le_of_le_one_left (Nat.cast_nonneg n) ((div_le_one ha_real).mpr (by exact_mod_cast hba.le))
  have hb_nn : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
  by_cases hn : k - 1 ≤ n
  · obtain ⟨S, hS, hSeq⟩ :=
      (cyclicallyOrderedExtremal k a b n).exists_codegree_eq_minCodegree (by simpa using hn)
    rw [← hSeq]
    rcases sub_le_cyclicallyOrderedExtremal_codegree hk hba hS with h1 | h2
    · have hdiv_ge : (n : ℝ) / (a : ℝ) - 1 ≤ ((n / a : ℕ) : ℝ) := by
        have hlt : (n : ℝ) < (((n / a : ℕ) : ℝ) + 1) * (a : ℝ) := by
          exact_mod_cast (Nat.lt_mul_div_succ n ha).trans_eq (mul_comm _ _)
        linarith [(div_lt_iff₀ ha_real).mpr hlt]
      have hreal1 : (b : ℝ) * ((n / a : ℕ) : ℝ) ≤
          ((cyclicallyOrderedExtremal k a b n).codegree S : ℝ) := by exact_mod_cast h1
      have hmul : (b : ℝ) * ((n : ℝ) / (a : ℝ) - 1) ≤ (b : ℝ) * ((n / a : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hdiv_ge hb_nn
      have heq : (b : ℝ) * ((n : ℝ) / (a : ℝ) - 1) = ((b : ℝ) / (a : ℝ)) * (n : ℝ) - (b : ℝ) := by
        ring
      have hk1 : (0 : ℝ) ≤ (k : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ k))
      linarith
    · have hreal2 : (n : ℝ) - ((k : ℝ) - 1) ≤
          ((cyclicallyOrderedExtremal k a b n).codegree S : ℝ) := by
        have hcast : ((n - (k - 1) : ℕ) : ℝ) ≤
            ((cyclicallyOrderedExtremal k a b n).codegree S : ℝ) := by exact_mod_cast h2
        rwa [Nat.cast_sub hn, Nat.cast_sub (by omega), Nat.cast_one] at hcast
      linarith
  · have hlt_km1 : (n : ℝ) < (k : ℝ) - 1 := by
      have hcast : (n : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n < k - 1)
      rwa [Nat.cast_sub (by omega), Nat.cast_one] at hcast
    have hmin_nn : (0 : ℝ) ≤ ((cyclicallyOrderedExtremal k a b n).minCodegree : ℝ) := by positivity
    linarith

end ExtremalConstruction

/-! ### 3. Extension Family and Upper/Lower Density Claims -/

section DensityClaims

/-- Parameter `δ = 1 / (4 a ^ 2)` (`main.tex:280`). -/
noncomputable def rationalDensityDelta (a : ℕ) : ℝ := 1 / (4 * (a : ℝ) ^ 2)

/-- Definitional unfolding of `rationalDensityDelta`. -/
lemma rationalDensityDelta_def (a : ℕ) : rationalDensityDelta a = 1 / (4 * (a : ℝ) ^ 2) := by rfl

/-- Subgraph order `m = max (4 a ^ 2 (k - 1)) M(δ)` (`main.tex:280`). -/
noncomputable def rationalDensitySubOrder (k a : ℕ) : ℕ :=
  max (4 * a ^ 2 * (k - 1)) (subLargeCodegreeThreshold k (rationalDensityDelta a))

/-- Definitional unfolding of `rationalDensitySubOrder`. -/
lemma rationalDensitySubOrder_def (k a : ℕ) :
    rationalDensitySubOrder k a =
      max (4 * a ^ 2 * (k - 1)) (subLargeCodegreeThreshold k (rationalDensityDelta a)) := by rfl

/-- Base family `ℋ` of all `m`-vertex `k`-graphs with `δ_{k-1}(H) ≥ (b / a - δ) m`
(`main.tex:282-283`). -/
noncomputable def rationalDensityBaseFamily (k a b : ℕ) :
    Set (Σ s : ℕ, TauCeti.UniformHypergraph k (Fin s)) :=
  {G | G.1 = rationalDensitySubOrder k a ∧
    (((b : ℝ) / (a : ℝ) - rationalDensityDelta a) * (rationalDensitySubOrder k a : ℝ) ≤
      (G.2.minCodegree : ℝ))}

/-- Definitional unfolding of `rationalDensityBaseFamily`. -/
lemma rationalDensityBaseFamily_def (k a b : ℕ) :
    rationalDensityBaseFamily k a b =
      {G | G.1 = rationalDensitySubOrder k a ∧
        (((b : ℝ) / (a : ℝ) - rationalDensityDelta a) * (rationalDensitySubOrder k a : ℝ) ≤
          (G.2.minCodegree : ℝ))} := by rfl

/-- `rationalDensityBaseFamily k a b` is finite. -/
theorem rationalDensityBaseFamily_finite (k a b : ℕ) :
    (rationalDensityBaseFamily k a b).Finite := by
  let m := rationalDensitySubOrder k a
  have : Finite (TauCeti.UniformHypergraph k (Fin m)) :=
    Finite.of_injective (fun H : TauCeti.UniformHypergraph k (Fin m) ↦ H.edges)
      fun _ _ h ↦ TauCeti.UniformHypergraph.ext h
  refine (Set.finite_range (fun H : TauCeti.UniformHypergraph k (Fin m) ↦
    (⟨m, H⟩ : Σ s : ℕ, TauCeti.UniformHypergraph k (Fin s)))).subset ?_
  rintro ⟨s, H⟩ ⟨hs, _⟩; subst hs; exact ⟨H, rfl⟩

/-- The finite forbidden family `ℋ(a, b + 1)` (`main.tex:283`). -/
noncomputable def rationalDensityFamily (k a b : ℕ) (hk : 1 ≤ k) :
    Set (Σ s : ℕ, TauCeti.UniformHypergraph k (Fin s)) :=
  familyExtension hk (rationalDensityBaseFamily k a b) a (b + 1)

/-- Definitional unfolding of `rationalDensityFamily`. -/
lemma rationalDensityFamily_def (k a b : ℕ) (hk : 1 ≤ k) :
    rationalDensityFamily k a b hk =
      familyExtension hk (rationalDensityBaseFamily k a b) a (b + 1) := by rfl

/-- `rationalDensityFamily k a b hk` is finite. -/
theorem rationalDensityFamily_finite (k a b : ℕ) (hk : 1 ≤ k) :
    (rationalDensityFamily k a b hk).Finite :=
  familyExtension_finite hk (rationalDensityBaseFamily_finite k a b) a (b + 1)

private lemma sum_range_mul_add {α : Type*} [AddCommMonoid α] (f : ℕ → α) (y b : ℕ) :
    ∑ t ∈ range y, ∑ j ∈ range b, f (t * b + j) = ∑ u ∈ range (y * b), f u := by
  induction y with
  | zero => simp
  | succ y ih => rw [sum_range_succ, Nat.succ_mul, sum_range_add, ih]

private def blockCount (a : ℕ) {m n : ℕ} (g : Fin m → Fin n) (i : ℕ) : ℕ :=
  #((univ : Finset (Fin m)).filter fun u ↦ (g u).val % a = i % a)

private lemma blockCount_mod (a : ℕ) {m n : ℕ} (g : Fin m → Fin n) {i j : ℕ}
    (h : i % a = j % a) : blockCount a g i = blockCount a g j := by
  dsimp only [blockCount]; rw [h]

private lemma sum_blockCount_eq {a m n : ℕ} (ha : 0 < a) (g : Fin m → Fin n) :
    ∑ p : Fin a, blockCount a g p.val = m := by
  have h1 : ∑ p : Fin a, blockCount a g p.val =
      ∑ p : Fin a, #((univ : Finset (Fin m)).filter fun u ↦ (g u).val % a = p.val) :=
    sum_congr rfl fun p _ ↦ by dsimp only [blockCount]; rw [Nat.mod_eq_of_lt p.isLt]
  rw [h1]; simp only [card_filter]; rw [sum_comm]
  calc ∑ u : Fin m, ∑ p : Fin a, (if (g u).val % a = p.val then 1 else 0)
      = ∑ _u : Fin m, 1 := sum_congr rfl fun u _ ↦ by
          rw [Finset.sum_eq_single ⟨(g u).val % a, Nat.mod_lt (g u).val ha⟩
            (fun p _ hne ↦ by simp [show (g u).val % a ≠ p.val from fun h ↦ hne (Fin.ext h.symm)])
            (by simp)]
          simp
    _ = m := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

private lemma sum_mod_shift_icc {a m : ℕ} (ha : 0 < a) (x : ℕ → ℕ)
    (hx_mod : ∀ i j, i % a = j % a → x i = x j) (i : ℕ)
    (hsum : ∑ p : Fin a, x p.val = m) :
    ∑ u ∈ Icc 1 a, x (i + a - u) = m := by
  let φ : ℕ → Fin a := fun u ↦ ⟨(i + a - u) % a, Nat.mod_lt _ ha⟩
  have hinj : Set.InjOn φ (Icc 1 a : Set ℕ) := fun u₁ hu₁ u₂ hu₂ hEq ↦
    sub_mod_injOn ha (fun _ h ↦ by have := mem_Icc.mp (mem_coe.mp h); omega)
      (fun _ h₁ _ h₂ _ ↦ by
        have := mem_Icc.mp (mem_coe.mp h₁); have := mem_Icc.mp (mem_coe.mp h₂); omega)
      hu₁ hu₂ (congrArg Fin.val hEq)
  have himg : (Icc 1 a).image φ = univ := eq_univ_of_card _
    (by rw [card_image_of_injOn hinj, Nat.card_Icc, Fintype.card_fin]; omega)
  rw [← hsum, ← himg, sum_image hinj]
  exact sum_congr rfl fun u _ ↦ hx_mod _ _ (Nat.mod_mod _ _).symm

private lemma sum_mod_shift_range {a m : ℕ} (ha : 0 < a) (x : ℕ → ℕ)
    (hx_mod : ∀ i j, i % a = j % a → x i = x j) (c : ℕ)
    (hsum : ∑ p : Fin a, x p.val = m) :
    ∑ j ∈ range a, x (c + j) = m := by
  let φ : ℕ → Fin a := fun j ↦ ⟨(c + j) % a, Nat.mod_lt _ ha⟩
  have hinj : Set.InjOn φ (range a : Set ℕ) := fun j₁ hj₁ j₂ hj₂ hEq ↦
    add_mod_injOn ha (fun _ h₁ _ h₂ _ ↦ by
      have := mem_range.mp (mem_coe.mp h₁); have := mem_range.mp (mem_coe.mp h₂); omega)
      hj₁ hj₂ (congrArg Fin.val hEq)
  have himg : (range a).image φ = univ :=
    eq_univ_of_card _ (by rw [card_image_of_injOn hinj, card_range, Fintype.card_fin])
  rw [← hsum, ← himg, sum_image hinj]
  exact sum_congr rfl fun j _ ↦ hx_mod _ _ (Nat.mod_mod _ _).symm

private lemma cyclicallyOrderedExtremal_block_lower {k a b m n : ℕ} (hk : 3 ≤ k) (hba : b < a)
    (ha2 : 2 ≤ a) (hm_ge_cube : 4 * a ^ 3 * (k - 1) ≤ m)
    {F : TauCeti.UniformHypergraph k (Fin m)}
    (hFdeg : ((b : ℝ) / (a : ℝ) - rationalDensityDelta a) * (m : ℝ) ≤ (F.minCodegree : ℝ))
    {g : Fin m → Fin n} (hFemb : F.IsEmbed (cyclicallyOrderedExtremal k a b n) g) :
    ∀ i : ℕ, ((b : ℝ) / (a : ℝ) - 2 * rationalDensityDelta a) * (m : ℝ) ≤
      ((∑ j ∈ range b, blockCount a g (i + j) : ℕ) : ℝ) := by
  intro i
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hginj : Function.Injective g := (isEmbed_iff.mp hFemb).1
  have hghom : F.IsHom (cyclicallyOrderedExtremal k a b n) g := (isEmbed_iff.mp hFemb).2
  have hm_real : 4 * (a : ℝ) ^ 3 * ((k : ℝ) - 1) ≤ (m : ℝ) := by
    have : ((4 * a ^ 3 * (k - 1) : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge_cube
    push_cast at this; rwa [Nat.cast_sub (by omega), Nat.cast_one] at this
  have hka_le_δm : ((k : ℝ) - 1) * (a : ℝ) ≤ rationalDensityDelta a * (m : ℝ) := by
    have h1 : ((k : ℝ) - 1) * (a : ℝ) =
        rationalDensityDelta a * (4 * (a : ℝ) ^ 3 * ((k : ℝ) - 1)) := by
      rw [rationalDensityDelta_def]; field_simp [ha_pos.ne']
    exact h1 ▸ mul_le_mul_of_nonneg_left hm_real (by rw [rationalDensityDelta_def]; positivity)
  by_contra hlt_sum; push Not at hlt_sum
  let S_idx := (Icc 1 a).filter fun t ↦ k - 1 ≤ blockCount a g (i + a - t)
  by_cases hne : S_idx.Nonempty
  · let t : ℕ := S_idx.min' hne
    have ht_mem := mem_filter.mp (min'_mem S_idx hne)
    have ht1 : 1 ≤ t := (mem_Icc.mp ht_mem.1).1
    have hta : t ≤ a := (mem_Icc.mp ht_mem.1).2
    have hx_small : ∀ u ∈ Ico 1 t, blockCount a g (i + a - u) ≤ k - 2 := fun u hu ↦ by
      have hu1 : 1 ≤ u := (mem_Ico.mp hu).1
      have hut : u < t := (mem_Ico.mp hu).2
      by_contra hge
      have hmin := min'_le S_idx u
        (mem_filter.mpr ⟨mem_Icc.mpr ⟨hu1, hut.le.trans hta⟩, by omega⟩)
      change t ≤ u at hmin
      omega
    let U : Finset (Fin m) :=
      (univ : Finset (Fin m)).filter fun u ↦ (g u).val % a = (i + a - t) % a
    obtain ⟨S', hS'U, hS'card⟩ := Finset.exists_subset_card_eq (show k - 1 ≤ #U from ht_mem.2)
    have hS'part : ∀ u ∈ S'.image g, u.val % a = (i + a - t) % a := fun v hv ↦ by
      rcases mem_image.mp hv with ⟨u, hu, rfl⟩; exact (mem_filter.mp (hS'U hu)).2
    have hSg_card : #(S'.image g) = k - 1 := by rw [card_image_of_injective _ hginj, hS'card]
    let p₀ : Fin a := ⟨(i + a - t) % a, Nat.mod_lt _ (by omega)⟩
    have hnbd_sub : (F.neighborhood S').image g ⊆
        (Icc 1 b).biUnion fun j ↦
          ((univ : Finset (Fin m)).filter fun u ↦ (g u).val % a = (i + a - t + j) % a).image g := by
      intro v hv; rcases mem_image.mp hv with ⟨w, hw, rfl⟩
      have hw_mem := (F.mem_neighborhood_iff_insert (by omega) hS'card).mp hw
      have hgv_nb : g w ∈ (cyclicallyOrderedExtremal k a b n).neighborhood (S'.image g) := by
        rw [(cyclicallyOrderedExtremal k a b n).mem_neighborhood_iff_insert (by omega) hSg_card]
        refine ⟨fun hmem ↦ ?_, by rw [← image_insert]; exact hghom.image_mem hw_mem.2⟩
        rcases mem_image.mp hmem with ⟨u, hu, huEq⟩; exact hw_mem.1 (hginj huEq ▸ hu)
      obtain ⟨j, hj, hj_mod⟩ :=
        (mem_neighborhood_cyclicallyOrderedExtremal_of_part hk hba hSg_card p₀ hS'part (g w)).mp
          hgv_nb
      refine mem_biUnion.mpr ⟨j, hj, mem_image_of_mem g (mem_filter.mpr ⟨mem_univ w, ?_⟩)⟩
      rw [hj_mod]; change ((i + a - t) % a + j) % a = (i + a - t + j) % a; rw [Nat.mod_add_mod]
    have hF_deg : ((b : ℝ) / (a : ℝ) - rationalDensityDelta a) * (m : ℝ) ≤
        (#(F.neighborhood S') : ℝ) := by
      rw [F.card_neighborhood_eq_codegree (by omega) hS'card]
      exact hFdeg.trans (by exact_mod_cast F.minCodegree_le_codegree hS'card)
    have hcard_le : #(F.neighborhood S') ≤ ∑ j ∈ Icc 1 b, blockCount a g (i + a - t + j) := by
      rw [← card_image_of_injective (F.neighborhood S') hginj]
      exact (card_le_card hnbd_sub).trans
        (card_biUnion_le.trans (sum_le_sum fun _ _ ↦ card_image_le))
    let sL := (Icc 1 b).filter (· < t)
    have hsL_inj : Set.InjOn (fun j ↦ t - j) (sL : Set ℕ) := fun j₁ hj₁ j₂ hj₂ hEq ↦ by
      have := (mem_filter.mp (mem_coe.mp hj₁)).2; have := (mem_filter.mp (mem_coe.mp hj₂)).2
      dsimp only at hEq; omega
    have hsplit_left :
        ∑ j ∈ sL, blockCount a g (i + a - t + j) ≤ ∑ u ∈ Ico 1 t, blockCount a g (i + a - u) := by
      have h1 : ∑ j ∈ sL, blockCount a g (i + a - t + j) =
          ∑ j ∈ sL, blockCount a g (i + a - (t - j)) := sum_congr rfl fun j hj ↦ by
        have := (mem_filter.mp hj).2; rw [show i + a - t + j = i + a - (t - j) by omega]
      rw [h1, ← sum_image (f := fun u ↦ blockCount a g (i + a - u)) hsL_inj]
      refine sum_le_sum_of_subset fun u hu ↦ ?_
      rcases mem_image.mp hu with ⟨j, hj, rfl⟩
      have hj1 := mem_Icc.mp (mem_filter.mp hj).1; have hj2 := (mem_filter.mp hj).2
      exact mem_Ico.mpr ⟨by omega, by omega⟩
    let sR := (Icc 1 b).filter (t ≤ ·)
    have hsR_inj : Set.InjOn (fun j ↦ j - t) (sR : Set ℕ) := fun j₁ hj₁ j₂ hj₂ hEq ↦ by
      have := (mem_filter.mp (mem_coe.mp hj₁)).2; have := (mem_filter.mp (mem_coe.mp hj₂)).2
      dsimp only at hEq; omega
    have hsplit_right :
        ∑ j ∈ sR, blockCount a g (i + a - t + j) ≤ ∑ v ∈ range b, blockCount a g (i + v) := by
      have h1 : ∑ j ∈ sR, blockCount a g (i + a - t + j) =
          ∑ j ∈ sR, blockCount a g (i + (j - t)) := sum_congr rfl fun j hj ↦ by
        have := (mem_filter.mp hj).2
        exact blockCount_mod a g
          (by rw [show i + a - t + j = i + (j - t) + a by omega, Nat.add_mod_right])
      rw [h1, ← sum_image (f := fun v ↦ blockCount a g (i + v)) hsR_inj]
      refine sum_le_sum_of_subset fun v hv ↦ ?_
      rcases mem_image.mp hv with ⟨j, hj, rfl⟩
      have hj1 := mem_Icc.mp (mem_filter.mp hj).1; have hj2 := (mem_filter.mp hj).2
      exact mem_range.mpr (by omega)
    have hsum_combine : ∑ j ∈ Icc 1 b, blockCount a g (i + a - t + j) ≤
        ∑ u ∈ Ico 1 t, blockCount a g (i + a - u) + ∑ v ∈ range b, blockCount a g (i + v) := by
      rw [← sum_filter_add_sum_filter_not (Icc 1 b) (· < t)]
      have hnot : (Icc 1 b).filter (fun j ↦ ¬ j < t) = sR := by ext j; simp [sR, not_lt]
      rw [hnot]; exact Nat.add_le_add hsplit_left hsplit_right
    have hsmall_sum :
        ((∑ u ∈ Ico 1 t, blockCount a g (i + a - u) : ℕ) : ℝ) < ((k : ℝ) - 1) * (a : ℝ) := by
      have hnat : ∑ u ∈ Ico 1 t, blockCount a g (i + a - u) ≤ (t - 1) * (k - 2) :=
        (sum_le_sum hx_small).trans_eq (by rw [sum_const, Nat.card_Ico, smul_eq_mul])
      have hlt_nat : (t - 1) * (k - 2) < (k - 1) * a :=
        ((Nat.mul_le_mul_left (t - 1) (by omega : k - 2 ≤ k - 1)).trans_lt
          (Nat.mul_lt_mul_of_pos_right (by omega : t - 1 < a) (by omega : 0 < k - 1))).trans_eq
          (mul_comm a (k - 1))
      have hcast : ((∑ u ∈ Ico 1 t, blockCount a g (i + a - u) : ℕ) : ℝ) < ((k - 1) * a : ℕ) := by
        exact_mod_cast hnat.trans_lt hlt_nat
      rwa [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one] at hcast
    have hcard_real : (#(F.neighborhood S') : ℝ) ≤
        ((∑ u ∈ Ico 1 t, blockCount a g (i + a - u) : ℕ) : ℝ) +
          ((∑ v ∈ range b, blockCount a g (i + v) : ℕ) : ℝ) := by
      exact_mod_cast hcard_le.trans hsum_combine
    rw [sub_mul] at hF_deg hlt_sum; linarith
  · have hall : ∀ u ∈ Icc 1 a, blockCount a g (i + a - u) ≤ k - 2 := fun u hu ↦ by
      by_contra hge; exact hne ⟨u, mem_filter.mpr ⟨hu, by omega⟩⟩
    have hm_le : m ≤ a * (k - 2) := by
      calc m = ∑ u ∈ Icc 1 a, blockCount a g (i + a - u) :=
            (sum_mod_shift_icc (by omega) _ (fun _ _ h ↦ blockCount_mod a g h) i
              (sum_blockCount_eq (by omega) g)).symm
        _ ≤ ∑ _u ∈ Icc 1 a, (k - 2) := sum_le_sum hall
        _ = a * (k - 2) := by rw [sum_const, Nat.card_Icc, smul_eq_mul]; simp
    have h1 : a * (k - 2) < a * (k - 1) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    have ha2_ge : 4 ≤ a ^ 2 := (by norm_num : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_left ha2 2)
    have ha3 : a ≤ 4 * a ^ 3 :=
      (one_mul a).symm.trans_le ((Nat.mul_le_mul_right a (by omega : 1 ≤ 4 * a ^ 2)).trans_eq
        (by ring))
    have h2 : a * (k - 1) ≤ 4 * a ^ 3 * (k - 1) := Nat.mul_le_mul_right _ ha3
    omega

private lemma cyclicallyOrderedExtremal_isFree {k a b n : ℕ} (hk : 3 ≤ k) (hb : 0 < b)
    (hba : b < a) (hcop : Nat.Coprime b a) :
    (cyclicallyOrderedExtremal k a b n).IsFree (rationalDensityFamily k a b (by omega)) := by
  rw [rationalDensityFamily_def, isFree_familyExtension_iff]
  rintro s F ⟨hs, hFdeg⟩ P hP hemb
  subst hs
  let m := rationalDensitySubOrder k a
  have ha2 : 2 ≤ a := by omega
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hm_ge_cube : 4 * a ^ 3 * (k - 1) ≤ m :=
    (four_mul_cube_mul_le_subLargeCodegreeThreshold hk ha2).trans (le_max_right _ _)
  have hm_real : 4 * (a : ℝ) ^ 3 * ((k : ℝ) - 1) ≤ (m : ℝ) := by
    have : ((4 * a ^ 3 * (k - 1) : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge_cube
    push_cast at this; rwa [Nat.cast_sub (by omega), Nat.cast_one] at this
  obtain ⟨f, hFemb, _, hfn⟩ := embeds_extendHypergraph_elim hemb
  let g : Fin m → Fin n := f ∘ Sum.inl
  have hginj : Function.Injective g := (isEmbed_iff.mp hFemb).1
  have hx_sum := cyclicallyOrderedExtremal_block_lower hk hba ha2 hm_ge_cube hFdeg hFemb
  obtain ⟨y, z, _, hya, _, hbez⟩ := exists_bezout_nat hb hba hcop
  have hx_ge_km1 : ∀ p : Fin a, k - 1 ≤ blockCount a g p.val := fun p ↦ by
    have hsum_y :
        (y : ℝ) * (((b : ℝ) / (a : ℝ) - 2 * rationalDensityDelta a) * (m : ℝ)) ≤
          ((∑ u ∈ range (y * b), blockCount a g (p.val + u) : ℕ) : ℝ) := by
      calc (y : ℝ) * (((b : ℝ) / (a : ℝ) - 2 * rationalDensityDelta a) * (m : ℝ))
          = ∑ _t ∈ range y, (((b : ℝ) / (a : ℝ) - 2 * rationalDensityDelta a) * (m : ℝ)) := by
              rw [sum_const, card_range, nsmul_eq_mul]
        _ ≤ ∑ t ∈ range y, ((∑ j ∈ range b, blockCount a g (p.val + (t * b + j)) : ℕ) : ℝ) :=
              sum_le_sum fun t _ ↦ by simpa [add_assoc] using hx_sum (p.val + t * b)
        _ = ((∑ u ∈ range (y * b), blockCount a g (p.val + u) : ℕ) : ℝ) := by
              rw [← sum_range_mul_add (fun u ↦ blockCount a g (p.val + u)) y b]; push_cast; rfl
    have hsplit :
        ∑ u ∈ range (y * b), blockCount a g (p.val + u) = blockCount a g p.val + z * m := by
      rw [show y * b = 1 + z * a by rw [mul_comm y b, hbez]; ring, sum_range_add]
      have h0 : ∑ u ∈ range 1, blockCount a g (p.val + u) = blockCount a g p.val := by simp
      have htail : ∑ u ∈ range (z * a), blockCount a g (p.val + (1 + u)) = z * m := by
        calc ∑ u ∈ range (z * a), blockCount a g (p.val + (1 + u))
            = ∑ t ∈ range z, ∑ j ∈ range a, blockCount a g (p.val + 1 + (t * a + j)) := by
                rw [sum_range_mul_add (fun u ↦ blockCount a g (p.val + 1 + u)) z a]
                exact sum_congr rfl fun u _ ↦ by ring_nf
          _ = ∑ _t ∈ range z, m := sum_congr rfl fun t _ ↦ by
                simpa [add_assoc] using
                  sum_mod_shift_range (by omega) (blockCount a g) (fun _ _ h ↦ blockCount_mod a g h)
                    (p.val + 1 + t * a) (sum_blockCount_eq (by omega) g)
          _ = z * m := by rw [sum_const, card_range, smul_eq_mul]
      rw [h0, htail]
    rw [hsplit] at hsum_y; push_cast at hsum_y
    have hyb_real : (y : ℝ) * ((b : ℝ) / (a : ℝ)) = (z : ℝ) + 1 / (a : ℝ) := by
      have hbez_r : (b : ℝ) * (y : ℝ) = (a : ℝ) * (z : ℝ) + 1 := by exact_mod_cast hbez
      calc (y : ℝ) * ((b : ℝ) / (a : ℝ)) = ((b : ℝ) * (y : ℝ)) / (a : ℝ) := by ring
        _ = ((a : ℝ) * (z : ℝ) + 1) / (a : ℝ) := by rw [hbez_r]
        _ = (z : ℝ) + 1 / (a : ℝ) := by field_simp [ha_pos.ne']
    have hyδ_le : 2 * rationalDensityDelta a * (y : ℝ) ≤ 1 / (2 * (a : ℝ)) := by
      have hy_r : (y : ℝ) ≤ (a : ℝ) := by exact_mod_cast hya
      calc 2 * rationalDensityDelta a * (y : ℝ) ≤ 2 * rationalDensityDelta a * (a : ℝ) :=
            mul_le_mul_of_nonneg_left hy_r (by rw [rationalDensityDelta_def]; positivity)
        _ = 1 / (2 * (a : ℝ)) := by rw [rationalDensityDelta_def]; field_simp [ha_pos.ne']; ring
    have hxp_ge : (1 / (2 * (a : ℝ))) * (m : ℝ) ≤ (blockCount a g p.val : ℝ) := by
      have h1 : (y : ℝ) * (((b : ℝ) / (a : ℝ) - 2 * rationalDensityDelta a) * (m : ℝ)) -
          (z : ℝ) * (m : ℝ) = (1 / (a : ℝ) - 2 * rationalDensityDelta a * (y : ℝ)) * (m : ℝ) := by
        calc (y : ℝ) * (((b : ℝ) / (a : ℝ) - 2 * rationalDensityDelta a) * (m : ℝ)) -
              (z : ℝ) * (m : ℝ) = ((y : ℝ) * ((b : ℝ) / (a : ℝ)) - (z : ℝ) -
                2 * rationalDensityDelta a * (y : ℝ)) * (m : ℝ) := by ring
          _ = (1 / (a : ℝ) - 2 * rationalDensityDelta a * (y : ℝ)) * (m : ℝ) := by
            rw [hyb_real]; ring
      have h2 : 1 / (2 * (a : ℝ)) ≤ 1 / (a : ℝ) - 2 * rationalDensityDelta a * (y : ℝ) := by
        have : 1 / (a : ℝ) - 1 / (2 * (a : ℝ)) = 1 / (2 * (a : ℝ)) := by
          field_simp [ha_pos.ne']; ring
        linarith
      have h3 := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg m); linarith
    have hk_lt_xp : ((k - 1 : ℕ) : ℝ) < (blockCount a g p.val : ℝ) := by
      have ha_r2 : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha2
      have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < k))
      have ha2_gt : (1 : ℝ) < 2 * (a : ℝ) ^ 2 :=
        (by norm_num : (1 : ℝ) < 2 * 2 ^ 2).trans_le (by gcongr)
      have hlow : (k : ℝ) - 1 < (1 / (2 * (a : ℝ))) * (4 * (a : ℝ) ^ 3 * ((k : ℝ) - 1)) := by
        have heq : (1 / (2 * (a : ℝ))) * (4 * (a : ℝ) ^ 3 * ((k : ℝ) - 1)) =
            2 * (a : ℝ) ^ 2 * ((k : ℝ) - 1) := by field_simp [ha_pos.ne']; ring
        rw [heq]; exact (one_mul _).symm.trans_lt (mul_lt_mul_of_pos_right ha2_gt hk1_pos)
      have hprod := mul_le_mul_of_nonneg_left hm_real (by positivity : 0 ≤ 1 / (2 * (a : ℝ)))
      rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith
    exact Nat.le_of_lt (by exact_mod_cast hk_lt_xp)
  have hS_each : ∀ p : Fin a, ∃ S_p : Finset (Fin m),
      #S_p = k - 1 ∧ ∀ u ∈ S_p, (g u).val % a = p.val := fun p ↦ by
    let U_p : Finset (Fin m) := (univ : Finset (Fin m)).filter fun u ↦ (g u).val % a = p.val
    have hle : k - 1 ≤ #U_p := by
      have := hx_ge_km1 p; dsimp only [blockCount] at this; rwa [Nat.mod_eq_of_lt p.isLt] at this
    obtain ⟨S_p, hSp_sub, hSp_card⟩ := Finset.exists_subset_card_eq hle
    exact ⟨S_p, hSp_card, fun u hu ↦ (mem_filter.mp (hSp_sub hu)).2⟩
  choose S_p hSp_card hSp_mod using hS_each
  have hSp_inj : Function.Injective S_p := fun p₁ p₂ hEq ↦ by
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by rw [hSp_card p₁]; omega : 0 < #(S_p p₁))
    exact Fin.ext ((hSp_mod p₁ u hu).symm.trans (hSp_mod p₂ u (hEq ▸ hu)))
  let T_set : Finset (Finset (Fin m)) := (univ : Finset (Fin a)).image S_p
  have hT_mem : T_set ∈ extensionCollections k (Fin m) a := by
    rw [mem_extensionCollections_iff]
    exact ⟨fun Y hY ↦ by rcases mem_image.mp hY with ⟨p, _, rfl⟩; exact hSp_card p,
      by rw [card_image_of_injective _ hSp_inj, card_univ, Fintype.card_fin]⟩
  let T : ExtensionIndex k (Fin m) a := ⟨T_set, hT_mem⟩
  have hPT_sub : P T ⊆ T_set := (mem_extensionChoices_iff.mp hP T).1
  have hPT_card : #(P T) = b + 1 := (mem_extensionChoices_iff.mp hP T).2
  let w : Fin n := f (Sum.inr T)
  let w₀ : ℕ := w.val % a
  let hitParts : Finset (Fin a) :=
    (Icc 1 b).image fun t ↦ ⟨(w₀ + a - t) % a, Nat.mod_lt _ (by omega)⟩
  have hhit_card : #hitParts ≤ b := card_image_le.trans_eq (by rw [Nat.card_Icc]; omega)
  have hsub_hit : P T ⊆ hitParts.image S_p := fun Y hY ↦ by
    obtain ⟨p, _, rfl⟩ := mem_image.mp (hPT_sub hY)
    refine mem_image_of_mem S_p ?_
    have hwnb := hfn T (S_p p) hY
    have hSc : #((S_p p).image g) = k - 1 := by rw [card_image_of_injective _ hginj, hSp_card p]
    have hSpart : ∀ v ∈ (S_p p).image g, v.val % a = p.val := fun v hv ↦ by
      rcases mem_image.mp hv with ⟨u, hu, rfl⟩; exact hSp_mod p u hu
    obtain ⟨t, ht, hwt⟩ :=
      (mem_neighborhood_cyclicallyOrderedExtremal_of_part hk hba hSc p hSpart w).mp hwnb
    refine mem_image.mpr ⟨t, ht, Fin.ext ?_⟩
    dsimp only; have htmem := mem_Icc.mp ht; have hpt : (p.val + t) % a = w₀ := hwt.symm
    by_cases hlt : p.val + t < a
    · rw [Nat.mod_eq_of_lt hlt] at hpt
      rw [show w₀ + a - t = p.val + a by omega, Nat.add_mod_right, Nat.mod_eq_of_lt p.isLt]
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hpt
      rw [show w₀ + a - t = p.val by omega, Nat.mod_eq_of_lt p.isLt]
  have hbad_card : b + 1 ≤ b :=
    hPT_card.symm.trans_le ((card_le_card hsub_hit).trans (card_image_le.trans hhit_card))
  omega

/-- **Claim `cl: upper`** (`main.tex:285-287`, `326-372`): `γ(ℋ(a, b + 1)) ≥ b / a`. -/
theorem rational_density_upper_claim {k a b : ℕ} (hk : 3 ≤ k) (hb : 0 < b) (hba : b < a)
    (hcop : Nat.Coprime b a) :
    (b : ℝ) / (a : ℝ) ≤ minCodegreeTuranDensity k (rationalDensityFamily k a b (by omega)) := by
  refine le_minCodegreeTuranDensity_of_seq fun ε hε ↦ ?_
  let n₀ : ℕ := Nat.ceil (((b : ℝ) + (k : ℝ)) / ε) + 1
  refine (eventually_atTop.mpr ⟨n₀, fun n hn ↦ ?_⟩).frequently
  refine ⟨cyclicallyOrderedExtremal k a b n,
    cyclicallyOrderedExtremal_isFree hk hb hba hcop, ?_⟩
  have hn_ge : ((b : ℝ) + (k : ℝ)) / ε ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (((b : ℝ) + (k : ℝ)) / ε) ≤ n))
  have hmul : (b : ℝ) + (k : ℝ) ≤ ε * (n : ℝ) := by
    have := (div_le_iff₀ hε).mp hn_ge; linarith
  have hlow := le_minCodegree_cyclicallyOrderedExtremal (n := n) hk hba
  rw [sub_mul]
  linarith

private lemma card_R_ge_of_minCodegree {k a b m n N : ℕ} (hk : 3 ≤ k) (ha_pos : (0 : ℝ) < (a : ℝ))
    (G : TauCeti.UniformHypergraph k (Fin n)) {g : Fin m → Fin n} (hginj : Function.Injective g)
    (hdeg : (b : ℝ) / (a : ℝ) * (n : ℝ) + (N : ℝ) ≤ (G.minCodegree : ℝ))
    (T : ExtensionIndex k (Fin m) a) :
    N ≤ #((univ : Finset (Fin n)).filter fun v ↦
      b + 1 ≤ #(T.1.filter fun Y ↦ v ∈ G.neighborhood (Y.image g))) := by
  let R_T := (univ : Finset (Fin n)).filter fun v ↦
    b + 1 ≤ #(T.1.filter fun Y ↦ v ∈ G.neighborhood (Y.image g))
  have hT_mem := mem_extensionCollections_iff.mp T.2
  have h_upper : ∑ Y ∈ T.1, #(G.neighborhood (Y.image g) ∩ (univ \ R_T)) ≤ n * b := by
    have h1 : ∀ Y ∈ T.1, #(G.neighborhood (Y.image g) ∩ (univ \ R_T)) =
        ∑ v ∈ univ \ R_T, if v ∈ G.neighborhood (Y.image g) then 1 else 0 := fun Y _ ↦ by
      rw [← card_filter]; congr 1; ext v; simp [and_comm]
    rw [sum_congr rfl h1, sum_comm, sum_congr rfl fun _ _ ↦ (card_filter _ _).symm]
    calc ∑ v ∈ univ \ R_T, #(T.1.filter fun Y ↦ v ∈ G.neighborhood (Y.image g))
        ≤ ∑ _v ∈ univ \ R_T, b := sum_le_sum fun v hv ↦ by
            have hv_not := (Finset.mem_sdiff.mp hv).2
            dsimp only [R_T] at hv_not; rw [mem_filter] at hv_not; push Not at hv_not
            have := hv_not (mem_univ v); omega
      _ = #(univ \ R_T) * b := by rw [sum_const, smul_eq_mul]
      _ ≤ n * b := Nat.mul_le_mul_right b ((card_le_univ _).trans_eq (Fintype.card_fin n))
  have h_lower_each : ∀ Y ∈ T.1,
      (b : ℝ) / (a : ℝ) * (n : ℝ) + (N : ℝ) - (#R_T : ℝ) ≤
        (#(G.neighborhood (Y.image g) ∩ (univ \ R_T)) : ℝ) := fun Y hY ↦ by
    have hYcard : #(Y.image g) = k - 1 := by
      rw [card_image_of_injective _ hginj, hT_mem.1 Y hY]
    have hnb_ge : (b : ℝ) / (a : ℝ) * (n : ℝ) + (N : ℝ) ≤ (#(G.neighborhood (Y.image g)) : ℝ) := by
      rw [G.card_neighborhood_eq_codegree (by omega) hYcard]
      exact hdeg.trans (by exact_mod_cast G.minCodegree_le_codegree hYcard)
    have hpart : (#(G.neighborhood (Y.image g)) : ℝ) ≤
        (#(G.neighborhood (Y.image g) ∩ (univ \ R_T)) : ℝ) + (#R_T : ℝ) := by
      exact_mod_cast (card_le_card fun v hv ↦ by
        by_cases hvR : v ∈ R_T
        · exact mem_union_right _ hvR
        · exact mem_union_left _ (mem_inter.mpr ⟨hv, Finset.mem_sdiff.mpr ⟨mem_univ v, hvR⟩⟩)).trans
        (card_union_le _ _)
    linarith
  have h_lower :
      (b : ℝ) * (n : ℝ) + (a : ℝ) * ((N : ℝ) - (#R_T : ℝ)) ≤
        ((∑ Y ∈ T.1, #(G.neighborhood (Y.image g) ∩ (univ \ R_T)) : ℕ) : ℝ) := by
    calc (b : ℝ) * (n : ℝ) + (a : ℝ) * ((N : ℝ) - (#R_T : ℝ))
        = (a : ℝ) * ((b : ℝ) / (a : ℝ) * (n : ℝ) + (N : ℝ) - (#R_T : ℝ)) := by
            field_simp [ha_pos.ne']; ring
      _ = ∑ _Y ∈ T.1, ((b : ℝ) / (a : ℝ) * (n : ℝ) + (N : ℝ) - (#R_T : ℝ)) := by
            rw [sum_const, hT_mem.2, nsmul_eq_mul]
      _ ≤ ∑ Y ∈ T.1, (#(G.neighborhood (Y.image g) ∩ (univ \ R_T)) : ℝ) := sum_le_sum h_lower_each
      _ = ((∑ Y ∈ T.1, #(G.neighborhood (Y.image g) ∩ (univ \ R_T)) : ℕ) : ℝ) := by
            push_cast; rfl
  have h_upper_r : ((∑ Y ∈ T.1, #(G.neighborhood (Y.image g) ∩ (univ \ R_T)) : ℕ) : ℝ) ≤
      (b : ℝ) * (n : ℝ) := by exact_mod_cast h_upper.trans_eq (mul_comm n b)
  have hNR : (N : ℝ) ≤ (#R_T : ℝ) := by
    by_contra hlt; have : 0 < (a : ℝ) * ((N : ℝ) - (#R_T : ℝ)) := mul_pos ha_pos (by linarith)
    linarith
  exact Nat.le_of_lt_succ (by exact_mod_cast (by linarith : (N : ℝ) < (#R_T : ℝ) + 1))

/-- **Claim `cl: lower`** (`main.tex:375-431`): `γ(ℋ(a, b + 1)) ≤ b / a`. -/
theorem rational_density_lower_claim {k a b : ℕ} (hk : 3 ≤ k) (hb : 0 < b) (hba : b < a) :
    minCodegreeTuranDensity k (rationalDensityFamily k a b (by omega)) ≤ (b : ℝ) / (a : ℝ) := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  let m : ℕ := rationalDensitySubOrder k a
  let δ : ℝ := rationalDensityDelta a
  let α : ℝ := (b : ℝ) / (a : ℝ)
  have hδ : 0 < δ := by dsimp only [δ]; rw [rationalDensityDelta_def]; positivity
  have hα' : 0 < α - δ := by
    have h1 : 1 / (a : ℝ) ≤ α := by dsimp only [α]; gcongr; exact_mod_cast (hb : 1 ≤ b)
    have ha_lt : (a : ℝ) < 4 * (a : ℝ) ^ 2 := by
      have ha2_r : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (by omega : 2 ≤ a)
      calc (a : ℝ) = 1 * (a : ℝ) := (one_mul _).symm
        _ < (4 * (a : ℝ)) * (a : ℝ) := mul_lt_mul_of_pos_right (by linarith) ha_pos
        _ = 4 * (a : ℝ) ^ 2 := by ring
    have h2 : δ < 1 / (a : ℝ) := by
      dsimp only [δ]; rw [rationalDensityDelta_def, one_div_lt_one_div (by positivity) ha_pos]
      exact ha_lt
    linarith
  have hsum : (α - δ) + δ < 1 := by
    have : α < 1 := (div_lt_one ha_pos).mpr (by exact_mod_cast hba)
    linarith
  have hm_sub : subLargeCodegreeThreshold k δ ≤ m := le_max_right _ _
  refine minCodegreeTuranDensity_le_of_threshold (div_nonneg hb_pos.le ha_pos.le) fun ε hε ↦ ?_
  let N : ℕ := extensionVertexCount k m a
  filter_upwards [eventually_ge_atTop (max m (Nat.ceil ((N : ℝ) / ε)))] with n hn G hGfree
  have hmn : m ≤ n := le_trans (le_max_left _ _) hn
  have hεn : (N : ℝ) ≤ ε * (n : ℝ) := by
    have hdiv : (N : ℝ) / ε ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hn)
    exact ((div_le_iff₀ hε).mp hdiv).trans_eq (mul_comm _ _)
  by_contra hlt_deg; push Not at hlt_deg
  have hdeg_sub : ((α - δ) + δ) * (n : ℝ) ≤ (G.minCodegree : ℝ) := by
    have h1 : α * (n : ℝ) ≤ (α + ε) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)
    rw [show (α - δ) + δ = α by ring]; exact h1.trans hlt_deg
  obtain ⟨F, hFemb, hFdeg⟩ :=
    exists_subhypergraph_minCodegree_gt (by omega : 2 ≤ k) hδ hα' hsum hm_sub hmn G hdeg_sub
  have hF_base : ⟨m, F⟩ ∈ rationalDensityBaseFamily k a b := ⟨rfl, hFdeg.le⟩
  rcases embeds_iff.mp hFemb with ⟨g, hg⟩
  have hginj : Function.Injective g := (isEmbed_iff.mp hg).1
  have hghom : F.IsHom G g := (isEmbed_iff.mp hg).2
  have hdeg_N : (b : ℝ) / (a : ℝ) * (n : ℝ) + (N : ℝ) ≤ (G.minCodegree : ℝ) := by
    have h1 : (b : ℝ) / (a : ℝ) * (n : ℝ) + (N : ℝ) ≤ (α + ε) * (n : ℝ) := by
      rw [add_mul]; dsimp only [α]; linarith
    exact h1.trans hlt_deg
  let R : ExtensionIndex k (Fin m) a → Finset (Fin n) := fun T ↦
    (univ : Finset (Fin n)).filter fun v ↦
      b + 1 ≤ #(T.1.filter fun Y ↦ v ∈ G.neighborhood (Y.image g))
  let V_F : Finset (Fin n) := (univ : Finset (Fin m)).image g
  have hVF_card : #V_F = m := by rw [card_image_of_injective _ hginj, card_univ, Fintype.card_fin]
  let A : ExtensionIndex k (Fin m) a → Finset (Fin n) := fun T ↦ R T \ V_F
  have hA_card : ∀ T, Fintype.card (ExtensionIndex k (Fin m) a) ≤ #(A T) := fun T ↦ by
    have hN : N = m + Fintype.card (ExtensionIndex k (Fin m) a) := by
      dsimp only [N]; rw [← card_sum_extensionIndex, Fintype.card_sum, Fintype.card_fin]
    have := card_R_ge_of_minCodegree hk ha_pos G hginj hdeg_N T
    have := card_sdiff_add_card_inter (R T) V_F
    have := card_le_card (inter_subset_right : R T ∩ V_F ⊆ V_F)
    dsimp only [A, R] at *; omega
  obtain ⟨w, hwinj, hwmem⟩ := greedy_distinct_choice A hA_card
  have hP_each : ∀ T : ExtensionIndex k (Fin m) a,
      ∃ P_T ⊆ T.1.filter (fun Y ↦ w T ∈ G.neighborhood (Y.image g)), #P_T = b + 1 := fun T ↦
    Finset.exists_subset_card_eq (mem_filter.mp (Finset.mem_sdiff.mp (hwmem T)).1).2
  choose P hP_sub hP_card using hP_each
  have hP_mem : P ∈ extensionChoices k (Fin m) a (b + 1) := by
    rw [mem_extensionChoices_iff]; exact fun T ↦ ⟨(hP_sub T).trans (filter_subset _ _), hP_card T⟩
  let φ : Fin m ⊕ ExtensionIndex k (Fin m) a → Fin n := Sum.elim g w
  have hφ_inj : Function.Injective φ := by
    rintro (u₁ | T₁) (u₂ | T₂) hEq
    · exact congrArg Sum.inl (hginj hEq)
    · change g u₁ = w T₂ at hEq
      exact absurd (hEq ▸ mem_image_of_mem g (mem_univ u₁)) (Finset.mem_sdiff.mp (hwmem T₂)).2
    · change w T₁ = g u₂ at hEq
      exact absurd (hEq.symm ▸ mem_image_of_mem g (mem_univ u₂)) (Finset.mem_sdiff.mp (hwmem T₁)).2
    · exact congrArg Sum.inr (hwinj hEq)
  have hφ_hom : (extendHypergraph (by omega : 1 ≤ k) F a (b + 1) P hP_mem).IsHom G φ := by
    rw [isHom_iff]; intro e he
    rcases mem_edges_extendHypergraph_iff.mp he with ⟨e₀, he₀, rfl⟩ | ⟨T, Y, hY, rfl⟩
    · rw [show (e₀.map Function.Embedding.inl).image φ = e₀.image g by
        rw [map_eq_image, image_image]; rfl]
      exact hghom.image_mem he₀
    · have hYT : Y ∈ T.1 := (mem_extensionChoices_iff.mp hP_mem T).1 hY
      have hYgc : #(Y.image g) = k - 1 := by
        rw [card_image_of_injective _ hginj, (mem_extensionCollections_iff.mp T.2).1 Y hYT]
      have hins : insert (w T) (Y.image g) ∈ G.edges :=
        ((G.mem_neighborhood_iff_insert (by omega) hYgc).mp
          (mem_filter.mp (hP_sub T hY)).2).2
      rw [show (insert (Sum.inr T) (Y.map Function.Embedding.inl)).image φ =
        insert (w T) (Y.image g) by rw [image_insert, map_eq_image, image_image]; rfl]
      exact hins
  rw [rationalDensityFamily_def, isFree_familyExtension_iff] at hGfree
  exact hGfree m F hF_base P hP_mem (embeds_iff.mpr ⟨φ, isEmbed_iff.mpr ⟨hφ_inj, hφ_hom⟩⟩)

end DensityClaims

/-! ### 4. Main Theorem (`thm:rational`, `main.tex:193-195`) -/

section MainTheorem

private lemma minCodegreeTuranDensity_complete_singleton {k : ℕ} :
    minCodegreeTuranDensity k {⟨k, complete k (Fin k)⟩} = 0 := by
  refine le_antisymm ?_ (minCodegreeTuranDensity_nonneg k _)
  refine minCodegreeTuranDensity_le_of_threshold le_rfl fun ε hε ↦ ?_
  filter_upwards [eventually_ge_atTop (max k 1)] with n hn H hHfree
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hn
  have hH_empty : H.edges = ∅ := by
    by_contra hne
    rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨e, he⟩
    let φ : Fin k ≃ ↥e := (Fintype.equivFinOfCardEq (by simp [H.edge_card e he])).symm
    let f : Fin k → Fin n := fun i ↦ (φ i).1
    have hfhom : (complete k (Fin k)).IsHom H f := by
      rw [isHom_iff]; intro e₀ he₀
      have he₀_univ : e₀ = univ :=
        eq_univ_of_card e₀ (by simpa using (complete k (Fin k)).edge_card e₀ he₀)
      have himg : e₀.image f = e := by
        rw [he₀_univ]; ext x; simp only [mem_image, mem_univ, true_and, f]
        exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (φ i).2, fun hx ↦ ⟨φ.symm ⟨x, hx⟩, by simp⟩⟩
      rwa [himg]
    exact (isFree_singleton_iff.mp hHfree)
      (embeds_iff.mpr ⟨f, isEmbed_iff.mpr ⟨Subtype.val_injective.comp φ.injective, hfhom⟩⟩)
  have hHeq : H = empty k (Fin n) :=
    TauCeti.UniformHypergraph.ext (hH_empty.trans edges_empty.symm)
  rw [hHeq, minCodegree_empty, Nat.cast_zero, zero_add]
  exact mul_pos hε hn_pos

/-- **Theorem `thm:rational` (`main.tex:193-195`)**: for every integer `k ≥ 3` and every rational
number `α ∈ [0, 1)`, there exists a finite family `ℱ` of `k`-uniform hypergraphs such that
`γ(ℱ) = α`. -/
theorem rational_codegree_density_realizable {k : ℕ} (hk : 3 ≤ k)
    {α : ℚ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃ ℱ : Set (Σ m : ℕ, TauCeti.UniformHypergraph k (Fin m)),
      ℱ.Finite ∧ minCodegreeTuranDensity k ℱ = (α : ℝ) := by
  rcases eq_or_lt_of_le hα0 with rfl | hα_pos
  · exact ⟨{⟨k, complete k (Fin k)⟩}, Set.finite_singleton _,
      by simpa using minCodegreeTuranDensity_complete_singleton⟩
  · let a : ℕ := α.den
    let b : ℕ := α.num.natAbs
    have ha_pos : 0 < a := Nat.pos_of_ne_zero α.den_nz
    have hnum_pos : 0 < α.num := Rat.num_pos.mpr hα_pos
    have hb_eq : (b : ℤ) = α.num := Int.natAbs_of_nonneg hnum_pos.le
    have hb_pos : 0 < b := by omega
    have hα_eq : ((b : ℚ) / (a : ℚ)) = α := by
      have := α.num_div_den; rwa [← hb_eq] at this
    have hba : b < a := by
      have : (b : ℚ) / (a : ℚ) < 1 := hα_eq.symm ▸ hα1
      exact_mod_cast (div_lt_one (Nat.cast_pos.mpr ha_pos : (0 : ℚ) < (a : ℚ))).mp this
    have hcop : Nat.Coprime b a := α.reduced
    have hα_real : ((b : ℝ) / (a : ℝ)) = (α : ℝ) := by rw [← hα_eq]; push_cast; rfl
    refine ⟨rationalDensityFamily k a b (by omega),
      rationalDensityFamily_finite k a b (by omega), ?_⟩
    rw [← hα_real]
    exact le_antisymm (rational_density_lower_claim hk hb_pos hba)
      (rational_density_upper_claim hk hb_pos hba hcop)

end MainTheorem

end Papers.arxiv_2601_00758
