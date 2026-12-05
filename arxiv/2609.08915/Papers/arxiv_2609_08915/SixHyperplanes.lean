module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Enkai Zhang, "Sharp order-preserving integer models for short additive equalities",
arXiv:2609.08915, https://arxiv.org/abs/2609.08915. Original paper copyright (c) 2026 the author,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2609_08915.Elementary
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Six Letters at Order Two: Hyperplanes, Gap Coordinates, and Mod-101 Minors

Order-two hyperplane exhaustion for six-letter strictly increasing alphabets, gap coordinates and
the integer-invertible cumulative-sum equivalence, and the exact mod-`101` `3 × 3` minor test
(`48 < 101`) from `M-sec:six`, `M-prop:six-classification`, `S-supp:hyperplanes`, and
`S-tab:hyperplanes` of Enkai Zhang,
*Sharp order-preserving integer models for short additive equalities* (`arXiv:2609.08915`).

## Main declarations

- `sixHypTable`, `tupleToFin6`, `sixHypRows`, `tripleRel`, `quadRel`, `sixHypRows_isBalanced`,
  `sixHypRows_balancedMass`, `exists_sixHypRows_of_strictMono_dotReal_eq_zero`,
  `exists_strictMono_dotReal_eq_zero_iff_sixHypRows`.
- `gapVector`, `cumGapRow`, `IsBalanced.dotReal_eq_sum_gapVector`, `cumGapEquiv`, `sixGapRows`.
- `abs_det_le_48_of_abs_le_two`, `det_eq_zero_iff_zmod101`, `sixDel`, `sixDelQ`, `minor3Int`,
  `sixDelQ_mem_span_two_iff_minor3Int`, `sixDelQ_mem_span_two_iff_minor3_zmod101`,
  `sixDelQ_mem_span_singleton_iff`.

## Source correspondence

- `M-sec:six`, `S-supp:hyperplanes`, `S-tab:hyperplanes`: `sixHypTable`, `sixHypRows`,
  `tripleRel`, `quadRel`, `exists_sixHypRows_of_strictMono_dotReal_eq_zero`,
  `exists_strictMono_dotReal_eq_zero_iff_sixHypRows`, `gapVector`, `cumGapRow`, `cumGapEquiv`,
  `sixGapRows`.
- `M-prop:six-classification` (mod-101 minor reduction): `abs_det_le_48_of_abs_le_two`,
  `det_eq_zero_iff_zmod101`, `sixDel`, `sixDelQ`, `minor3Int`,
  `sixDelQ_mem_span_two_iff_minor3Int`, `sixDelQ_mem_span_two_iff_minor3_zmod101`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_08915

section Hyperplanes35

/-- Explicit 6-tuple table of the 35 order-two hyperplanes in `S-tab:hyperplanes` order. -/
def sixHypTable : Array (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) := #[
  (1,-2,1,0,0,0), (1,-2,0,1,0,0), (1,-2,0,0,1,0),
  (1,-2,0,0,0,1), (1,0,-2,1,0,0), (1,0,-2,0,1,0),
  (1,0,-2,0,0,1), (1,0,0,-2,1,0), (1,0,0,-2,0,1),
  (1,0,0,0,-2,1), (0,1,-2,1,0,0), (0,1,-2,0,1,0),
  (0,1,-2,0,0,1), (0,1,0,-2,1,0), (0,1,0,-2,0,1),
  (0,1,0,0,-2,1), (0,0,1,-2,1,0), (0,0,1,-2,0,1),
  (0,0,1,0,-2,1), (0,0,0,1,-2,1), (1,-1,-1,1,0,0),
  (1,-1,-1,0,1,0), (1,-1,-1,0,0,1), (1,-1,0,-1,1,0),
  (1,-1,0,-1,0,1), (1,-1,0,0,-1,1), (1,0,-1,-1,1,0),
  (1,0,-1,-1,0,1), (1,0,-1,0,-1,1), (1,0,0,-1,-1,1),
  (0,1,-1,-1,1,0), (0,1,-1,-1,0,1), (0,1,-1,0,-1,1),
  (0,1,0,-1,-1,1), (0,0,1,-1,-1,1)]

/-- Convert a 6-tuple of integers to a vector `Fin 6 → ℤ`. -/
def tupleToFin6 (t : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) : Fin 6 → ℤ
  | 0 => t.1 | 1 => t.2.1 | 2 => t.2.2.1
  | 3 => t.2.2.2.1 | 4 => t.2.2.2.2.1 | 5 => t.2.2.2.2.2

@[simp] theorem tupleToFin6_zero (t : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) : tupleToFin6 t 0 = t.1 := rfl
@[simp] theorem tupleToFin6_one (t : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) : tupleToFin6 t 1 = t.2.1 := rfl
@[simp] theorem tupleToFin6_two (t : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) : tupleToFin6 t 2 = t.2.2.1 := rfl
@[simp] theorem tupleToFin6_three (t : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) :
    tupleToFin6 t 3 = t.2.2.2.1 := rfl
@[simp] theorem tupleToFin6_four (t : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) :
    tupleToFin6 t 4 = t.2.2.2.2.1 := rfl
@[simp] theorem tupleToFin6_five (t : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) :
    tupleToFin6 t 5 = t.2.2.2.2.2 := rfl

/-- The 35 order-two hyperplane rows on six letters in table order. -/
def sixHypRows (r : Fin 35) : Fin 6 → ℤ :=
  tupleToFin6 (sixHypTable[r.val]'(lt_of_lt_of_eq r.isLt rfl))

/-- Definitional unfolding of `sixHypRows`. -/
theorem sixHypRows_def (r : Fin 35) :
    sixHypRows r = tupleToFin6 (sixHypTable[r.val]'(lt_of_lt_of_eq r.isLt rfl)) := rfl

/-- Three-letter arithmetic-progression relation `e_i - 2 e_j + e_k`. -/
def tripleRel {m : ℕ} (i j k : Fin m) : Fin m → ℤ :=
  Pi.single i 1 - (2 : ℤ) • Pi.single j 1 + Pi.single k 1

/-- Definitional unfolding of `tripleRel`. -/
theorem tripleRel_def {m : ℕ} (i j k : Fin m) :
    tripleRel i j k = Pi.single i 1 - (2 : ℤ) • Pi.single j 1 + Pi.single k 1 := rfl

/-- Coordinate evaluation of `tripleRel`. -/
@[simp, grind =] theorem tripleRel_apply {m : ℕ} (i j k x : Fin m) :
    tripleRel i j k x =
      (if x = i then 1 else 0) - 2 * (if x = j then 1 else 0) + (if x = k then 1 else 0) := by
  simp [tripleRel_def, Pi.single_apply, eq_comm]

/-- Four-letter sum relation `e_i - e_j - e_k + e_l`. -/
def quadRel {m : ℕ} (i j k l : Fin m) : Fin m → ℤ :=
  Pi.single i 1 - Pi.single j 1 - Pi.single k 1 + Pi.single l 1

/-- Definitional unfolding of `quadRel`. -/
theorem quadRel_def {m : ℕ} (i j k l : Fin m) :
    quadRel i j k l = Pi.single i 1 - Pi.single j 1 - Pi.single k 1 + Pi.single l 1 := rfl

/-- Coordinate evaluation of `quadRel`. -/
@[simp, grind =] theorem quadRel_apply {m : ℕ} (i j k l x : Fin m) :
    quadRel i j k l x =
      (if x = i then 1 else 0) - (if x = j then 1 else 0) -
        (if x = k then 1 else 0) + (if x = l then 1 else 0) := by
  simp [quadRel_def, Pi.single_apply, eq_comm]

/-- Every hyperplane row in `sixHypRows` is balanced. -/
theorem sixHypRows_isBalanced (r : Fin 35) : IsBalanced (sixHypRows r) := by
  rw [isBalanced_iff]; revert r; decide

/-- Every hyperplane row in `sixHypRows` has mass `2`. -/
@[simp] theorem sixHypRows_balancedMass (r : Fin 35) : balancedMass (sixHypRows r) = 2 := by
  rw [balancedMass_def]; revert r; decide

/-- Every hyperplane row in `sixHypRows` is nonzero. -/
theorem sixHypRows_ne_zero (r : Fin 35) : sixHypRows r ≠ 0 := fun h0 ↦ by
  have hm := sixHypRows_balancedMass r; rw [h0, balancedMass_zero] at hm; omega

/-- Distinct indices in `Fin 35` yield distinct hyperplane rows. -/
theorem sixHypRows_injective : Function.Injective sixHypRows := by
  intro i j hij
  have hcoord : ∀ x : Fin 6, sixHypRows i x = sixHypRows j x := congrFun hij
  revert i j hcoord; decide

/-- Every hyperplane row has leading nonzero coordinate equal to `1`. -/
theorem sixHypRows_first_one (r : Fin 35) :
    ∃ x : Fin 6, sixHypRows r x = 1 ∧ ∀ y < x, sixHypRows r y = 0 := by revert r; decide

/-- Every ordered triple `(i, j, k)` appears in the first `20` rows of `sixHypRows`. -/
theorem exists_sixHypRows_triple {i j k : Fin 6} (hij : i < j) (hjk : j < k) :
    ∃ r : Fin 35, r.val < 20 ∧ sixHypRows r = tripleRel i j k := by
  suffices h : ∃ r : Fin 35, r.val < 20 ∧ ∀ x : Fin 6, sixHypRows r x = tripleRel i j k x by
    obtain ⟨r, hr, hfun⟩ := h; exact ⟨r, hr, funext hfun⟩
  revert i j k hij hjk; decide

/-- Every ordered quadruple `(i, j, k, l)` appears in the last `15` rows of `sixHypRows`. -/
theorem exists_sixHypRows_quad {i j k l : Fin 6} (hij : i < j) (hjk : j < k) (hkl : k < l) :
    ∃ r : Fin 35, 20 ≤ r.val ∧ sixHypRows r = quadRel i j k l := by
  suffices h : ∃ r : Fin 35, 20 ≤ r.val ∧ ∀ x : Fin 6, sixHypRows r x = quadRel i j k l x by
    obtain ⟨r, hr, hfun⟩ := h; exact ⟨r, hr, funext hfun⟩
  revert i j k l hij hjk hkl; decide

private lemma sum_nat_eq_one_iff {m : ℕ} {f : Fin m → ℕ} :
    ∑ i, f i = 1 ↔ ∃ a, f = Pi.single a 1 := by
  refine ⟨fun hs ↦ ?_, by rintro ⟨a, rfl⟩; simp⟩
  have hne : ∃ a, f a ≠ 0 := by by_contra h; push Not at h; simp [h] at hs
  obtain ⟨a, ha⟩ := hne
  have hle : f a ≤ 1 := hs ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a)
  have hfa : f a = 1 := by omega
  refine ⟨a, funext fun j ↦ ?_⟩
  by_cases hja : j = a
  · subst hja; simp [hfa]
  · have hsum2 : f a + f j ≤ ∑ i, f i := by
      have hle2 := Finset.sum_le_sum_of_subset_of_nonneg (f := f) (Finset.subset_univ {a, j})
        (fun _ _ _ ↦ Nat.zero_le _)
      rwa [Finset.sum_pair (Ne.symm hja)] at hle2
    rw [hs, hfa] at hsum2; simp [hja]; omega

private lemma sum_nat_eq_two_exists {m : ℕ} {f : Fin m → ℕ} (hs : ∑ i, f i = 2) :
    ∃ a b : Fin m, a ≤ b ∧ f = Pi.single a 1 + Pi.single b 1 := by
  have hne : ∃ a, f a ≠ 0 := by by_contra h; push Not at h; simp [h] at hs
  obtain ⟨a, ha⟩ := hne
  let f' : Fin m → ℕ := fun i ↦ if i = a then f i - 1 else f i
  have hf_eq : ∀ i, f i = f' i + (Pi.single a (1 : ℕ) : Fin m → ℕ) i := fun i ↦ by
    by_cases hi : i = a <;> simp [f', hi]; omega
  have hs' : ∑ i, f' i = 1 := by
    have hsum : ∑ i, f i = ∑ i, f' i + ∑ i, (Pi.single a (1 : ℕ) : Fin m → ℕ) i := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ hf_eq i
    rw [hs, Finset.sum_pi_single'] at hsum; simp at hsum; omega
  obtain ⟨b, hb⟩ := sum_nat_eq_one_iff.mp hs'
  have hsum_fun : f = Pi.single a 1 + Pi.single b 1 := by
    ext i; rw [hf_eq i, hb, Pi.add_apply, add_comm]
  rcases le_total a b with hab | hba
  · exact ⟨a, b, hab, hsum_fun⟩
  · exact ⟨b, a, hba, by rwa [add_comm] at hsum_fun⟩

private lemma dotReal_sub_nat {m : ℕ} (T : Fin m → ℝ) (u v : Fin m → ℕ)
    {δ : Fin m → ℤ} (hδ : ∀ i, δ i = (u i : ℤ) - (v i : ℤ)) :
    dotReal T δ = ∑ i, (u i : ℝ) * T i - ∑ i, (v i : ℝ) * T i := by
  rw [dotReal_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hR : (δ i : ℝ) = (u i : ℝ) - (v i : ℝ) := by exact_mod_cast hδ i
  rw [hR, sub_mul]

/-- **Order-two hyperplane exhaustion**: every nonzero balanced relation of mass at most `2`
vanishing on a strictly increasing `6`-letter alphabet equals `± sixHypRows r`. -/
theorem exists_sixHypRows_of_strictMono_dotReal_eq_zero {T : Fin 6 → ℝ} (hT : StrictMono T)
    {δ : Fin 6 → ℤ} (hne : δ ≠ 0) (hbal : IsBalanced δ) (hmass : balancedMass δ ≤ 2)
    (hdot : dotReal T δ = 0) :
    ∃ r : Fin 35, δ = sixHypRows r ∨ δ = -sixHypRows r := by
  have hmass_ne : balancedMass δ ≠ 0 := by rwa [ne_eq, hbal.balancedMass_eq_zero_iff]
  let u : Fin 6 → ℕ := fun i ↦ (δ i).toNat
  let v : Fin 6 → ℕ := fun i ↦ (-δ i).toNat
  have hδ_uv : ∀ i, δ i = (u i : ℤ) - (v i : ℤ) := fun i ↦ by dsimp [u, v]; omega
  have hu_sum : ∑ i, u i = balancedMass δ := by rw [balancedMass_def]
  have hv_sum : ∑ i, v i = balancedMass δ := by
    rw [← hbal.balancedMass_neg_eq, balancedMass_def]; rfl
  rcases (by omega : balancedMass δ = 1 ∨ balancedMass δ = 2) with hm1 | hm2
  · obtain ⟨a, ha⟩ := sum_nat_eq_one_iff.mp (hu_sum.trans hm1)
    obtain ⟨b, hb⟩ := sum_nat_eq_one_iff.mp (hv_sum.trans hm1)
    have hdot_ab : dotReal T δ = T a - T b := by
      rw [dotReal_sub_nat T u v hδ_uv, ha, hb]; simp [Pi.single_apply]
    have hab : a = b := hT.injective (sub_eq_zero.mp (hdot_ab ▸ hdot))
    exfalso; apply hne; ext i; simp [hδ_uv i, ha, hb, hab]
  · obtain ⟨p₁, p₂, hp_le, hp⟩ := sum_nat_eq_two_exists (hu_sum.trans hm2)
    obtain ⟨q₁, q₂, hq_le, hq⟩ := sum_nat_eq_two_exists (hv_sum.trans hm2)
    have hdot_pq : T p₁ + T p₂ = T q₁ + T q₂ := by
      have hdr : dotReal T δ = (T p₁ + T p₂) - (T q₁ + T q₂) := by
        rw [dotReal_sub_nat T u v hδ_uv, hp, hq]
        simp [Pi.single_apply, add_mul, Finset.sum_add_distrib]
      linarith
    have cancel : ∀ a₁ a₂ b₁ b₂ : Fin 6, a₁ = b₁ → T a₁ + T a₂ = T b₁ + T b₂ →
        u = Pi.single a₁ 1 + Pi.single a₂ 1 → v = Pi.single b₁ 1 + Pi.single b₂ 1 → False := by
      intro a₁ a₂ b₁ b₂ h1 heq hu' hv'
      have h2 : a₂ = b₂ := hT.injective (by rw [h1] at heq; linarith)
      apply hne; ext i; simp [hδ_uv i, hu', hv', h1, h2]
    have hdisj : p₁ ≠ q₁ ∧ p₁ ≠ q₂ ∧ p₂ ≠ q₁ ∧ p₂ ≠ q₂ :=
      ⟨fun h ↦ cancel p₁ p₂ q₁ q₂ h hdot_pq hp hq,
       fun h ↦ cancel p₁ p₂ q₂ q₁ h (by linarith) hp (by rwa [add_comm] at hq),
       fun h ↦ cancel p₂ p₁ q₁ q₂ h (by linarith) (by rwa [add_comm] at hp) hq,
       fun h ↦ cancel p₂ p₁ q₂ q₁ h (by linarith) (by rwa [add_comm] at hp)
         (by rwa [add_comm] at hq)⟩
    have hδ_pq : ∀ x : Fin 6, δ x = (if x = p₁ then 1 else 0) + (if x = p₂ then 1 else 0) -
        (if x = q₁ then 1 else 0) - (if x = q₂ then 1 else 0) := fun x ↦ by
      rw [hδ_uv x, hp, hq]; simp [Pi.single_apply, eq_comm]; omega
    rcases lt_or_eq_of_le hp_le with hp_lt | rfl <;>
      rcases lt_or_eq_of_le hq_le with hq_lt | rfl
    · rcases lt_or_gt_of_ne hdisj.1 with hpq1 | hqp1
      · have hqp2 : q₂ < p₂ := (lt_or_gt_of_ne hdisj.2.2.2).resolve_left
          fun hpq2 ↦ by linarith [hT hpq1, hT hpq2]
        obtain ⟨r, _, hr⟩ := exists_sixHypRows_quad hpq1 hq_lt hqp2
        refine ⟨r, Or.inl (hr ▸ funext fun x ↦ ?_)⟩; rw [hδ_pq x, quadRel_apply]; omega
      · have hpq2 : p₂ < q₂ := (lt_or_gt_of_ne hdisj.2.2.2).resolve_right
          fun hqp2 ↦ by linarith [hT hqp1, hT hqp2]
        obtain ⟨r, _, hr⟩ := exists_sixHypRows_quad hqp1 hp_lt hpq2
        refine ⟨r, Or.inr (hr ▸ funext fun x ↦ ?_)⟩
        rw [Pi.neg_apply, hδ_pq x, quadRel_apply]; omega
    · have hpq1 : p₁ < q₁ := (lt_or_gt_of_ne hdisj.1).resolve_right
        fun h ↦ by linarith [hT h, hT (lt_trans h hp_lt)]
      have hqp2 : q₁ < p₂ := (lt_or_gt_of_ne hdisj.2.2.1).resolve_left
        fun h ↦ by linarith [hT hpq1, hT h]
      obtain ⟨r, _, hr⟩ := exists_sixHypRows_triple hpq1 hqp2
      refine ⟨r, Or.inl (hr ▸ funext fun x ↦ ?_)⟩; rw [hδ_pq x, tripleRel_apply]; omega
    · have hqp1 : q₁ < p₁ := (lt_or_gt_of_ne hdisj.1).resolve_left
        fun h ↦ by linarith [hT h, hT (lt_trans h hq_lt)]
      have hpq2 : p₁ < q₂ := (lt_or_gt_of_ne hdisj.2.1).resolve_right
        fun h ↦ by linarith [hT hqp1, hT h]
      obtain ⟨r, _, hr⟩ := exists_sixHypRows_triple hqp1 hpq2
      refine ⟨r, Or.inr (hr ▸ funext fun x ↦ ?_)⟩
      rw [Pi.neg_apply, hδ_pq x, tripleRel_apply]; omega
    · exact absurd (hT.injective (by linarith)) hdisj.1

/-- Every nonzero relation in `zeroProfile 2 T` for strictly increasing `T` is `± sixHypRows r`. -/
theorem exists_sixHypRows_of_mem_zeroProfile {T : Fin 6 → ℝ} (hT : StrictMono T)
    {δ : Fin 6 → ℤ} (hδ : δ ∈ zeroProfile 2 T) (hne : δ ≠ 0) :
    ∃ r : Fin 35, δ = sixHypRows r ∨ δ = -sixHypRows r := by
  rw [mem_zeroProfile_iff] at hδ
  exact exists_sixHypRows_of_strictMono_dotReal_eq_zero hT hne hδ.1 hδ.2.1 hδ.2.2

/-- Membership of `sixHypRows r` in `zeroProfile 2 T` reduces to vanishing of `dotReal T`. -/
theorem sixHypRows_mem_zeroProfile_iff (T : Fin 6 → ℝ) (r : Fin 35) :
    sixHypRows r ∈ zeroProfile 2 T ↔ dotReal T (sixHypRows r) = 0 := by
  rw [mem_zeroProfile_iff]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨sixHypRows_isBalanced r, (sixHypRows_balancedMass r).le, h⟩⟩

/-- Negating `sixHypRows r` preserves membership in `zeroProfile 2 T`. -/
theorem neg_sixHypRows_mem_zeroProfile_iff (T : Fin 6 → ℝ) (r : Fin 35) :
    -sixHypRows r ∈ zeroProfile 2 T ↔ sixHypRows r ∈ zeroProfile 2 T := by
  simp only [mem_zeroProfile_iff, sixHypRows_isBalanced, IsBalanced.neg,
    (sixHypRows_isBalanced r).balancedMass_neg_eq, sixHypRows_balancedMass, dotReal_neg_right,
    neg_eq_zero]

end Hyperplanes35

section GapCoordinates

/-- Gap coordinates `g_j = T (j + 1) - T j` of a real alphabet `T : Fin (m + 1) → ℝ`. -/
def gapVector {m : ℕ} (T : Fin (m + 1) → ℝ) : Fin m → ℝ :=
  fun j ↦ T j.succ - T j.castSucc

/-- Definitional unfolding of `gapVector`. -/
theorem gapVector_def {m : ℕ} (T : Fin (m + 1) → ℝ) :
    gapVector T = fun j ↦ T j.succ - T j.castSucc := rfl

/-- Coordinate evaluation of `gapVector`. -/
@[simp, grind =] theorem gapVector_apply {m : ℕ} (T : Fin (m + 1) → ℝ) (j : Fin m) :
    gapVector T j = T j.succ - T j.castSucc := rfl

/-- Every gap coordinate of a strictly increasing alphabet is positive. -/
theorem gapVector_pos {m : ℕ} {T : Fin (m + 1) → ℝ} (hT : StrictMono T) (j : Fin m) :
    0 < gapVector T j := sub_pos.mpr (hT Fin.castSucc_lt_succ)

/-- Cumulative-tail gap row `A_j = ∑_{i ≥ j + 1} δ_i`. -/
def cumGapRow {m : ℕ} (δ : Fin (m + 1) → ℤ) : Fin m → ℤ :=
  fun j ↦ ∑ i : Fin (m + 1), if j.succ ≤ i then δ i else 0

/-- Definitional unfolding of `cumGapRow`. -/
theorem cumGapRow_def {m : ℕ} (δ : Fin (m + 1) → ℤ) :
    cumGapRow δ = fun j ↦ ∑ i : Fin (m + 1), if j.succ ≤ i then δ i else 0 := rfl

/-- Coordinate evaluation of `cumGapRow`. -/
theorem cumGapRow_apply {m : ℕ} (δ : Fin (m + 1) → ℤ) (j : Fin m) :
    cumGapRow δ j = ∑ i : Fin (m + 1), if j.succ ≤ i then δ i else 0 := rfl

/-- `cumGapRow` maps `0` to `0`. -/
@[simp, grind =] theorem cumGapRow_zero {m : ℕ} : cumGapRow (0 : Fin (m + 1) → ℤ) = 0 := by
  ext j; simp [cumGapRow_apply]

/-- `cumGapRow` commutes with negation. -/
@[simp, grind =] theorem cumGapRow_neg {m : ℕ} (δ : Fin (m + 1) → ℤ) :
    cumGapRow (-δ) = -cumGapRow δ := by
  ext j; rw [Pi.neg_apply, cumGapRow_apply, cumGapRow_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp

/-- `cumGapRow` is additive. -/
@[simp, grind =] theorem cumGapRow_add {m : ℕ} (δ₁ δ₂ : Fin (m + 1) → ℤ) :
    cumGapRow (δ₁ + δ₂) = cumGapRow δ₁ + cumGapRow δ₂ := by
  ext j
  rw [Pi.add_apply, cumGapRow_apply, cumGapRow_apply, cumGapRow_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp

/-- `cumGapRow` preserves subtraction. -/
@[simp, grind =] theorem cumGapRow_sub {m : ℕ} (δ₁ δ₂ : Fin (m + 1) → ℤ) :
    cumGapRow (δ₁ - δ₂) = cumGapRow δ₁ - cumGapRow δ₂ := by
  ext j
  rw [Pi.sub_apply, cumGapRow_apply, cumGapRow_apply, cumGapRow_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp

/-- `cumGapRow` is `ℤ`-homogeneous. -/
@[grind =] theorem cumGapRow_zsmul {m : ℕ} (c : ℤ) (δ : Fin (m + 1) → ℤ) :
    cumGapRow (c • δ) = c • cumGapRow δ := by
  ext j; simp [cumGapRow_apply, mul_ite, Finset.mul_sum]

private lemma sum_gapVector_prefix {m : ℕ} (T : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    (∑ j : Fin m, if j.succ ≤ i then gapVector T j else 0) = T i - T 0 := by
  induction i using Fin.induction with
  | zero => simp
  | succ k ih =>
    have hsplit : ∀ j : Fin m,
        (if j.succ ≤ k.succ then gapVector T j else 0) =
          (if j.succ ≤ k.castSucc then gapVector T j else 0) +
            (if j = k then gapVector T j else 0) := fun j ↦ by
      by_cases hj : j = k
      · subst hj; simp
      · have hiff : j.succ ≤ k.succ ↔ j.succ ≤ k.castSucc := by
          simp only [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]
          have hne : j.val ≠ k.val := Fin.val_ne_iff.mpr hj
          omega
        simp [hiff, hj]
    rw [Finset.sum_congr rfl fun j _ ↦ hsplit j, Finset.sum_add_distrib, ih]
    simp [gapVector_apply]

/-- **Gap-coordinate pairing formula**: for any balanced `δ`, `dotReal T δ` equals the pairing
of `cumGapRow δ` with `gapVector T`. -/
theorem IsBalanced.dotReal_eq_sum_gapVector {m : ℕ} (T : Fin (m + 1) → ℝ) {δ : Fin (m + 1) → ℤ}
    (hδ : IsBalanced δ) :
    dotReal T δ = ∑ j : Fin m, (cumGapRow δ j : ℝ) * gapVector T j := by
  have hsum_cast : (∑ j : Fin m, (cumGapRow δ j : ℝ) * gapVector T j) =
      ∑ i : Fin (m + 1), (δ i : ℝ) * (T i - T 0) := by
    calc ∑ j : Fin m, (cumGapRow δ j : ℝ) * gapVector T j
        = ∑ j : Fin m, ∑ i : Fin (m + 1),
            (δ i : ℝ) * (if j.succ ≤ i then gapVector T j else 0) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [cumGapRow_apply, Int.cast_sum, apply_ite Int.cast, Int.cast_zero,
            Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
      _ = ∑ i : Fin (m + 1), ∑ j : Fin m,
            (δ i : ℝ) * (if j.succ ≤ i then gapVector T j else 0) := Finset.sum_comm
      _ = ∑ i : Fin (m + 1), (δ i : ℝ) * (T i - T 0) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.mul_sum, sum_gapVector_prefix]
  rw [hsum_cast, dotReal_def]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  have hbalR : ∑ i : Fin (m + 1), (δ i : ℝ) = 0 := by exact_mod_cast (isBalanced_iff δ).mp hδ
  rw [hbalR, zero_mul, sub_zero]

/-- Cumulative-tail operator on `Fin m → R`. -/
def cumSumTail {R : Type*} [AddCommGroup R] {m : ℕ} (v : Fin m → R) : Fin m → R :=
  fun j ↦ ∑ k : Fin m, if j ≤ k then v k else 0

/-- Forward-difference operator on `Fin m → R` inverting `cumSumTail`. -/
def diffHeadTail {R : Type*} [AddCommGroup R] {m : ℕ} (a : Fin m → R) : Fin m → R :=
  fun j ↦ if h : j.val + 1 < m then a j - a ⟨j.val + 1, h⟩ else a j

private lemma cumSumTail_eq_add_succ {R : Type*} [AddCommGroup R] {m : ℕ} (v : Fin m → R)
    {j : Fin m} (hj : j.val + 1 < m) :
    cumSumTail v j = v j + cumSumTail v ⟨j.val + 1, hj⟩ := by
  simp only [cumSumTail]
  have hsplit : ∀ k : Fin m, (if j ≤ k then v k else 0) =
      (if k = j then v k else 0) + (if (⟨j.val + 1, hj⟩ : Fin m) ≤ k then v k else 0) := fun k ↦ by
    by_cases hkj : k = j
    · subst hkj; simp [Fin.le_iff_val_le_val]
    · have hiff : j ≤ k ↔ (⟨j.val + 1, hj⟩ : Fin m) ≤ k := by
        simp only [Fin.le_iff_val_le_val]
        have hne : k.val ≠ j.val := Fin.val_ne_iff.mpr hkj; omega
      simp [hkj, hiff]
  rw [Finset.sum_congr rfl fun k _ ↦ hsplit k, Finset.sum_add_distrib]; simp

lemma diffHeadTail_cumSumTail {R : Type*} [AddCommGroup R] {m : ℕ} (v : Fin m → R) :
    diffHeadTail (cumSumTail v) = v := by
  ext j; dsimp [diffHeadTail]; split_ifs with h
  · rw [cumSumTail_eq_add_succ v h]; abel
  · simp only [cumSumTail]
    rw [Finset.sum_eq_single j (fun k _ hkj ↦ ite_eq_right_iff.mpr fun hjk ↦
      False.elim (hkj (Fin.ext (by have := Fin.le_iff_val_le_val.mp hjk; omega))))
      (fun hm ↦ absurd (Finset.mem_univ j) hm)]
    simp

lemma cumSumTail_diffHeadTail {R : Type*} [AddCommGroup R] {m : ℕ} (a : Fin m → R) :
    cumSumTail (diffHeadTail a) = a := by
  ext j
  have haux : ∀ d : ℕ, ∀ j : Fin m, m - 1 - j.val ≤ d →
      cumSumTail (diffHeadTail a) j = a j := by
    intro d; induction d with
    | zero =>
      intro j hd
      have hlast : ¬ j.val + 1 < m := by omega
      have honly : ∀ k : Fin m, j ≤ k → k = j := fun k hk ↦ by
        ext; have := Fin.le_iff_val_le_val.mp hk; omega
      simp only [cumSumTail]
      rw [Finset.sum_eq_single j (fun k _ hkj ↦ ite_eq_right_iff.mpr fun hk ↦
        False.elim (hkj (honly k hk))) (fun hm ↦ absurd (Finset.mem_univ j) hm)]
      simp [diffHeadTail, hlast]
    | succ d ih =>
      intro j hd; by_cases hj : j.val + 1 < m
      · rw [cumSumTail_eq_add_succ _ hj, ih ⟨j.val + 1, hj⟩ (by dsimp; omega)]
        simp [diffHeadTail, hj]
      · exact ih j (by omega)
  exact haux m j (by omega)

/-- The `R`-linear equivalence between deleted coordinates and cumulative gap coordinates. -/
def cumGapEquiv (R : Type*) [CommRing R] (m : ℕ) : (Fin m → R) ≃ₗ[R] (Fin m → R) where
  toFun := cumSumTail
  map_add' v₁ v₂ := by
    ext j
    have h : ∀ k, (if j ≤ k then v₁ k + v₂ k else 0) =
        (if j ≤ k then v₁ k else 0) + (if j ≤ k then v₂ k else 0) := fun k ↦ by split_ifs <;> simp
    simp only [cumSumTail, Pi.add_apply, h, Finset.sum_add_distrib]
  map_smul' c v := by ext j; simp [cumSumTail, mul_ite, Finset.mul_sum]
  invFun := diffHeadTail
  left_inv := diffHeadTail_cumSumTail
  right_inv := cumSumTail_diffHeadTail

/-- Evaluation of `cumGapEquiv`. -/
@[simp] theorem cumGapEquiv_apply (R : Type*) [CommRing R] (m : ℕ) (v : Fin m → R) :
    cumGapEquiv R m v = cumSumTail v := rfl

/-- Evaluation of `(cumGapEquiv R m).symm`. -/
@[simp] theorem cumGapEquiv_symm_apply (R : Type*) [CommRing R] (m : ℕ) (a : Fin m → R) :
    (cumGapEquiv R m).symm a = diffHeadTail a := rfl

/-- `cumGapRow δ` equals `cumGapEquiv ℤ m (deleteZero δ)`. -/
theorem cumGapEquiv_deleteZero {m : ℕ} (δ : Fin (m + 1) → ℤ) :
    cumGapEquiv ℤ m (deleteZero δ) = cumGapRow δ := by
  ext j
  simp only [cumGapEquiv_apply, cumSumTail, cumGapRow_apply]
  rw [Fin.sum_univ_succ]
  have hj0 : ¬ j.succ ≤ 0 := Fin.not_le.mpr (Fin.succ_pos j)
  simp only [hj0, ↓reduceIte, zero_add]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [Fin.succ_le_succ_iff, deleteZero_apply]

/-- Applying `(cumGapEquiv ℤ m).symm` to `cumGapRow δ` recovers `deleteZero δ`. -/
theorem cumGapEquiv_symm_cumGapRow {m : ℕ} (δ : Fin (m + 1) → ℤ) :
    (cumGapEquiv ℤ m).symm (cumGapRow δ) = deleteZero δ := by
  rw [← cumGapEquiv_deleteZero δ, (cumGapEquiv ℤ m).symm_apply_apply]

/-- Restoring coordinate `0` after `(cumGapEquiv ℤ m).symm` recovers any balanced `δ`. -/
theorem restoreZero_symm_cumGapRow {m : ℕ} {δ : Fin (m + 1) → ℤ} (hδ : IsBalanced δ) :
    restoreZero ((cumGapEquiv ℤ m).symm (cumGapRow δ)) = δ := by
  rw [cumGapEquiv_symm_cumGapRow, hδ.restoreZero_deleteZero]

/-- The `35` order-two hyperplane rows in `5`-dimensional gap coordinates. -/
def sixGapRows (r : Fin 35) : Fin 5 → ℤ := cumGapRow (sixHypRows r)

/-- Definitional unfolding of `sixGapRows`. -/
theorem sixGapRows_def (r : Fin 35) : sixGapRows r = cumGapRow (sixHypRows r) := rfl

/-- Coordinate evaluation of `sixGapRows`. -/
theorem sixGapRows_apply (r : Fin 35) (j : Fin 5) :
    sixGapRows r j = cumGapRow (sixHypRows r) j := rfl

/-- Pairing `sixHypRows r` with `T` equals pairing `sixGapRows r` with `gapVector T`. -/
theorem sixGapRows_dot_gapVector (T : Fin 6 → ℝ) (r : Fin 35) :
    dotReal T (sixHypRows r) = ∑ j : Fin 5, (sixGapRows r j : ℝ) * gapVector T j :=
  (sixHypRows_isBalanced r).dotReal_eq_sum_gapVector T

private lemma exists_strictMono_of_pos_neg_cumGapRow {m : ℕ} {δ : Fin (m + 1) → ℤ}
    (hbal : IsBalanced δ) (hpos : ∃ j₁ : Fin m, 0 < cumGapRow δ j₁)
    (hneg : ∃ j₂ : Fin m, cumGapRow δ j₂ < 0) :
    ∃ T : Fin (m + 1) → ℝ, StrictMono T ∧ dotReal T δ = 0 := by
  let a := cumGapRow δ
  let P : ℝ := ∑ j : Fin m, if 0 < a j then (a j : ℝ) else 0
  let N : ℝ := ∑ j : Fin m, if a j < 0 then (-a j : ℝ) else 0
  have hP_pos : 0 < P := by
    obtain ⟨j₁, hj₁⟩ := hpos
    have h1 : (0 : ℝ) < (a j₁ : ℝ) := Int.cast_pos.mpr hj₁
    have hle := Finset.single_le_sum (f := fun j : Fin m ↦ if 0 < a j then (a j : ℝ) else 0)
      (fun j _ ↦ by split_ifs with h <;> [exact_mod_cast h.le; exact le_rfl])
      (Finset.mem_univ j₁)
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hj₁ h] at hle
    exact lt_of_lt_of_le h1 hle
  have hN_pos : 0 < N := by
    obtain ⟨j₂, hj₂⟩ := hneg
    have h1 : (0 : ℝ) < (-a j₂ : ℝ) := neg_pos.mpr (Int.cast_lt_zero.mpr hj₂)
    have hle := Finset.single_le_sum (f := fun j : Fin m ↦ if a j < 0 then (-a j : ℝ) else 0)
      (fun j _ ↦ by split_ifs with h <;> [exact_mod_cast (by omega : 0 ≤ -a j); exact le_rfl])
      (Finset.mem_univ j₂)
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hj₂ h] at hle
    exact lt_of_lt_of_le h1 hle
  let g : Fin m → ℝ := fun j ↦ if 0 < a j then N else if a j < 0 then P else 1
  have hg_pos : ∀ j : Fin m, 0 < g j := fun j ↦ by dsimp [g]; split_ifs <;> linarith
  let T : Fin (m + 1) → ℝ := fun i ↦ ∑ j : Fin m, if j.castSucc < i then g j else 0
  have hT_sub : ∀ j : Fin m, T j.succ - T j.castSucc = g j := fun j ↦ by
    dsimp [T]; rw [← Finset.sum_sub_distrib]
    have hterm : ∀ k : Fin m, (if k.castSucc < j.succ then g k else 0) -
        (if k.castSucc < j.castSucc then g k else 0) = if k = j then g k else 0 := fun k ↦ by
      by_cases hkj : k = j
      · subst hkj; simp
      · have hiff : k.castSucc < j.succ ↔ k.castSucc < j.castSucc := by
          simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
          have hne : k.val ≠ j.val := Fin.val_ne_iff.mpr hkj; omega
        simp [hiff, hkj]
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k]; simp
  refine ⟨T, Fin.strictMono_iff_lt_succ.mpr fun j ↦ by linarith [hT_sub j, hg_pos j], ?_⟩
  rw [hbal.dotReal_eq_sum_gapVector T, show gapVector T = g from funext hT_sub]
  have hterm : ∀ j : Fin m, (a j : ℝ) * g j =
      N * (if 0 < a j then (a j : ℝ) else 0) - P * (if a j < 0 then (-a j : ℝ) else 0) := by
    intro j; dsimp [g]; rcases lt_trichotomy (a j) 0 with hlt | heq | hgt
    · have hnot : ¬ 0 < a j := not_lt.mpr hlt.le; simp [hlt, hnot]; ring
    · simp [heq]
    · have hnot : ¬ a j < 0 := not_lt.mpr hgt.le; simp [hgt, hnot]; ring
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum]
  change N * P - P * N = 0; ring

/-- Every hyperplane row `sixHypRows r` vanishes on some strictly increasing real alphabet. -/
theorem sixHypRows_exists_strictMono_dotReal_eq_zero (r : Fin 35) :
    ∃ T : Fin 6 → ℝ, StrictMono T ∧ dotReal T (sixHypRows r) = 0 := by
  have hsigns : (∃ j₁ : Fin 5, 0 < sixGapRows r j₁) ∧ (∃ j₂ : Fin 5, sixGapRows r j₂ < 0) := by
    revert r; decide
  exact exists_strictMono_of_pos_neg_cumGapRow (sixHypRows_isBalanced r) hsigns.1 hsigns.2

/-- **Order-two hyperplane characterization**: a nonzero balanced `δ : Fin 6 → ℤ` of mass `≤ 2`
vanishes on some strictly increasing `T : Fin 6 → ℝ` iff `δ = ± sixHypRows r`. -/
theorem exists_strictMono_dotReal_eq_zero_iff_sixHypRows {δ : Fin 6 → ℤ}
    (hne : δ ≠ 0) (hbal : IsBalanced δ) (hmass : balancedMass δ ≤ 2) :
    (∃ T : Fin 6 → ℝ, StrictMono T ∧ dotReal T δ = 0) ↔
      ∃ r : Fin 35, δ = sixHypRows r ∨ δ = -sixHypRows r := by
  refine ⟨fun ⟨T, hT, hdot⟩ ↦
    exists_sixHypRows_of_strictMono_dotReal_eq_zero hT hne hbal hmass hdot, ?_⟩
  rintro ⟨r, rfl | rfl⟩
  · exact sixHypRows_exists_strictMono_dotReal_eq_zero r
  · obtain ⟨T, hT, hdot⟩ := sixHypRows_exists_strictMono_dotReal_eq_zero r
    exact ⟨T, hT, by rw [dotReal_neg_right, hdot, neg_zero]⟩

end GapCoordinates

section Mod101Minors

/-- Any `3 × 3` integer matrix with entries of absolute value `≤ 2` has `|M.det| ≤ 48`. -/
theorem abs_det_le_48_of_abs_le_two {M : Matrix (Fin 3) (Fin 3) ℤ}
    (hM : ∀ i j, |M i j| ≤ 2) : |M.det| ≤ 48 := by
  rw [Matrix.det_apply']
  have hterm : ∀ σ : Equiv.Perm (Fin 3),
      |((Equiv.Perm.sign σ : ℤˣ) : ℤ) * ∏ i : Fin 3, M (σ i) i| ≤ 8 := fun σ ↦ by
    rw [abs_mul]
    have hsgn : |((Equiv.Perm.sign σ : ℤˣ) : ℤ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    have hprod : |∏ i : Fin 3, M (σ i) i| ≤ ∏ _ : Fin 3, (2 : ℤ) := by
      rw [Finset.abs_prod]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ hM (σ i) i
    simpa [hsgn] using hprod
  calc |∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign σ : ℤˣ) : ℤ) * ∏ i : Fin 3, M (σ i) i|
      ≤ ∑ σ : Equiv.Perm (Fin 3),
          |((Equiv.Perm.sign σ : ℤˣ) : ℤ) * ∏ i : Fin 3, M (σ i) i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Equiv.Perm (Fin 3), (8 : ℤ) := Finset.sum_le_sum fun σ _ ↦ hterm σ
    _ = 48 := by
      have hcard : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by decide
      simp [hcard]

/-- Because `48 < 101`, a `3 × 3` matrix with entries in `[-2, 2]` has `det = 0` iff
`det ≡ 0 (mod 101)`. -/
theorem det_eq_zero_iff_zmod101 {M : Matrix (Fin 3) (Fin 3) ℤ}
    (hM : ∀ i j, |M i j| ≤ 2) : M.det = 0 ↔ (M.det : ZMod 101) = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  refine ⟨fun h ↦ h ▸ dvd_zero _, fun ⟨k, hk⟩ ↦ ?_⟩
  have h48 := abs_det_le_48_of_abs_le_two hM
  rw [hk, abs_mul] at h48
  norm_num at h48
  have hk0 : k = 0 := by
    by_contra hne
    have hk_ge : 1 ≤ |k| := Int.one_le_abs hne
    nlinarith
  rw [hk, hk0, mul_zero]

/-- The `5`-dimensional deleted coordinate row `deleteZero (sixHypRows r)`. -/
def sixDel (r : Fin 35) : Fin 5 → ℤ := deleteZero (sixHypRows r)

/-- Definitional unfolding of `sixDel`. -/
theorem sixDel_def (r : Fin 35) : sixDel r = deleteZero (sixHypRows r) := rfl

/-- Coordinate evaluation of `sixDel`. -/
theorem sixDel_apply (r : Fin 35) (x : Fin 5) : sixDel r x = sixHypRows r x.succ := rfl

/-- Rational embedding of `sixDel r`. -/
def sixDelQ (r : Fin 35) : Fin 5 → ℚ := fun x ↦ (sixDel r x : ℚ)

/-- Definitional unfolding of `sixDelQ`. -/
theorem sixDelQ_def (r : Fin 35) : sixDelQ r = fun x ↦ (sixDel r x : ℚ) := rfl

/-- Every coordinate of `sixDel r` has absolute value at most `2`. -/
theorem abs_sixDel_le_two (r : Fin 35) (x : Fin 5) : |sixDel r x| ≤ 2 := by
  have h := (sixHypRows_isBalanced r).natAbs_le_balancedMass x.succ
  rw [sixHypRows_balancedMass] at h
  rw [sixDel_apply]
  exact abs_le.mpr ⟨by omega, by omega⟩

/-- Every rational deleted hyperplane row `sixDelQ r` is nonzero. -/
theorem sixDelQ_ne_zero (r : Fin 35) : sixDelQ r ≠ 0 := fun h0 ↦ by
  have hZ : sixDel r = 0 := by ext x; exact Int.cast_eq_zero.mp (congrFun h0 x)
  have hbal : sixHypRows r = 0 := by
    rw [← (sixHypRows_isBalanced r).restoreZero_deleteZero, ← sixDel_def, hZ]
    ext i; refine Fin.cases (by simp) (fun _ ↦ rfl) i
  exact sixHypRows_ne_zero r hbal

private lemma sixDelQ_not_smul {i j : Fin 35} (hij : i ≠ j) (c : ℚ) :
    sixDelQ j ≠ c • sixDelQ i := by
  intro heq
  have hc0 : c ≠ 0 := by rintro rfl; simp only [zero_smul] at heq; exact sixDelQ_ne_zero j heq
  have hsucc : ∀ x : Fin 5, (sixHypRows j x.succ : ℚ) = c * (sixHypRows i x.succ : ℚ) := fun x ↦ by
    simpa [sixDelQ, sixDel_apply] using congrFun heq x
  have h0 : (sixHypRows j 0 : ℚ) = c * (sixHypRows i 0 : ℚ) := by
    have hbi : (sixHypRows i 0 : ℚ) = -∑ x : Fin 5, (sixHypRows i x.succ : ℚ) := by
      have hs : sixHypRows i 0 + ∑ x : Fin 5, sixHypRows i x.succ = 0 := by
        rw [← Fin.sum_univ_succ]; exact (isBalanced_iff _).mp (sixHypRows_isBalanced i)
      exact_mod_cast (by omega : sixHypRows i 0 = -∑ x : Fin 5, sixHypRows i x.succ)
    have hbj : (sixHypRows j 0 : ℚ) = -∑ x : Fin 5, (sixHypRows j x.succ : ℚ) := by
      have hs : sixHypRows j 0 + ∑ x : Fin 5, sixHypRows j x.succ = 0 := by
        rw [← Fin.sum_univ_succ]; exact (isBalanced_iff _).mp (sixHypRows_isBalanced j)
      exact_mod_cast (by omega : sixHypRows j 0 = -∑ x : Fin 5, sixHypRows j x.succ)
    rw [hbj, hbi, Finset.sum_congr rfl fun x _ ↦ hsucc x, ← Finset.mul_sum]; ring
  have hall : ∀ y : Fin 6, (sixHypRows j y : ℚ) = c * (sixHypRows i y : ℚ) := Fin.cases h0 hsucc
  obtain ⟨xi, hxi1, hxi0⟩ := sixHypRows_first_one i
  obtain ⟨xj, hxj1, hxj0⟩ := sixHypRows_first_one j
  have hx_eq : xi = xj := by
    rcases lt_trichotomy xi xj with hlt | heq' | hgt
    · exfalso; have := hall xi; rw [hxj0 xi hlt, hxi1] at this; exact hc0 (by simpa using this.symm)
    · exact heq'
    · exfalso; have := hall xj; rw [hxj1, hxi0 xj hgt] at this; simp at this
  subst hx_eq
  have hc1 : c = 1 := by have := hall xi; rw [hxj1, hxi1] at this; simpa using this.symm
  apply hij; apply sixHypRows_injective; ext y
  exact Int.cast_injective (α := ℚ) (by simpa [hc1] using (hall y).symm)

/-- Any two distinct deleted hyperplane rows are linearly independent over `ℚ`. -/
theorem sixDelQ_two_linearIndependent {i j : Fin 35} (hij : i ≠ j) :
    LinearIndependent ℚ ![sixDelQ i, sixDelQ j] := by
  rw [Fintype.linearIndependent_iff]
  intro f hf
  have hsum : f 0 • sixDelQ i + f 1 • sixDelQ j = 0 := by simpa [Fin.sum_univ_two] using hf
  have hf1 : f 1 = 0 := by
    by_contra h1
    have hsm : sixDelQ j = (-(f 0 / f 1)) • sixDelQ i := by
      ext x; have hx := congrFun hsum x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx ⊢
      field_simp [h1]; linarith
    exact sixDelQ_not_smul hij (-(f 0 / f 1)) hsm
  have hf0 : f 0 = 0 := by
    rw [hf1, zero_smul, add_zero, smul_eq_zero] at hsum
    exact hsum.resolve_right (sixDelQ_ne_zero i)
  intro k; fin_cases k <;> assumption

/-- The `3 × 3` integer minor of `[sixDel i; sixDel j; sixDel k]` on columns `(a, b, c)`. -/
def minor3Int (i j k : Fin 35) (a b c : Fin 5) : ℤ :=
  (Matrix.of fun r s : Fin 3 ↦ (![sixDel i, sixDel j, sixDel k] r) (![a, b, c] s)).det

/-- Definitional unfolding of `minor3Int`. -/
theorem minor3Int_def (i j k : Fin 35) (a b c : Fin 5) :
    minor3Int i j k a b c =
      (Matrix.of fun r s : Fin 3 ↦ (![sixDel i, sixDel j, sixDel k] r) (![a, b, c] s)).det :=
  rfl

private lemma det3_swap12 (M : Matrix (Fin 3) (Fin 5) ℚ) (x y z : Fin 5) :
    (M.submatrix id ![x, y, z]).det = -(M.submatrix id ![y, x, z]).det := by
  rw [Matrix.det_fin_three, Matrix.det_fin_three]
  simp only [Matrix.submatrix_apply, id_eq]; dsimp; ring

private lemma det3_swap23 (M : Matrix (Fin 3) (Fin 5) ℚ) (x y z : Fin 5) :
    (M.submatrix id ![x, y, z]).det = -(M.submatrix id ![x, z, y]).det := by
  rw [Matrix.det_fin_three, Matrix.det_fin_three]
  simp only [Matrix.submatrix_apply, id_eq]; dsimp; ring

private lemma mem_span_pair_iff_forall_det_eq_zero {u v w : Fin 5 → ℚ}
    (huv : LinearIndependent ℚ ![u, v]) :
    w ∈ Submodule.span ℚ {u, v} ↔
      ∀ a b c : Fin 5, a < b → b < c →
        ((Matrix.of ![u, v, w]).submatrix id ![a, b, c]).det = 0 := by
  let M : Matrix (Fin 3) (Fin 5) ℚ := Matrix.of ![u, v, w]
  have hrow : M.row = ![u, v, w] := by ext r c; simp [M]
  have hspan_nli : w ∈ Submodule.span ℚ {u, v} ↔ ¬ LinearIndependent ℚ M.row := by
    rw [hrow]
    constructor
    · intro hw hli
      rw [Submodule.mem_span_insert] at hw
      obtain ⟨α, z, hz, hw_eq⟩ := hw
      rw [Submodule.mem_span_singleton] at hz; obtain ⟨β, rfl⟩ := hz
      have hcomb : ∑ r : Fin 3, ![α, β, -1] r • (![u, v, w] : Fin 3 → Fin 5 → ℚ) r = 0 := by
        ext x; simp [Fin.sum_univ_three, hw_eq]
      have hzero := Fintype.linearIndependent_iff.mp hli ![α, β, -1] hcomb 2
      norm_num at hzero
    · intro hnli
      rw [Fintype.linearIndependent_iff] at hnli; push Not at hnli
      obtain ⟨f, hcomb, r₀, hr₀⟩ := hnli
      have hsum : f 0 • u + f 1 • v + f 2 • w = 0 := by
        simpa [Fin.sum_univ_three, add_assoc] using hcomb
      have hf2 : f 2 ≠ 0 := by
        intro h2; rw [h2, zero_smul, add_zero] at hsum
        have hf01 := Fintype.linearIndependent_iff.mp huv ![f 0, f 1]
          (by simpa [Fin.sum_univ_two] using hsum)
        have h0 := hf01 0; have h1 := hf01 1; fin_cases r₀ <;> contradiction
      rw [Submodule.mem_span_insert]
      refine ⟨-(f 0 / f 2), (-(f 1 / f 2)) • v, Submodule.smul_mem _ _
        (Submodule.mem_span_singleton_self v), ?_⟩
      ext x; have hx := congrFun hsum x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx ⊢
      field_simp [hf2]; linarith
  have hminor : ¬ LinearIndependent ℚ M.row ↔
      ∀ e : Fin 3 ↪ Fin 5, (M.submatrix id e).det = 0 := by
    rw [Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero]; simp
  rw [hspan_nli, hminor]
  refine ⟨fun h a b c hab hbc ↦ h ⟨![a, b, c], fun x y hxy ↦ by
    fin_cases x <;> fin_cases y <;> simp_all <;> omega⟩, fun h e ↦ ?_⟩
  have h' : ∀ a b c : Fin 5, a < b → b < c → (M.submatrix id ![a, b, c]).det = 0 := h
  have he_eq : (e : Fin 3 → Fin 5) = ![e 0, e 1, e 2] := by ext x; fin_cases x <;> rfl
  rw [show (M.submatrix id e).det = (M.submatrix id ![e 0, e 1, e 2]).det from
    congrArg (fun f ↦ (M.submatrix id f).det) he_eq]
  have h01 : e 0 ≠ e 1 := fun eq ↦ by simpa using e.injective eq
  have h02 : e 0 ≠ e 2 := fun eq ↦ by simpa using e.injective eq
  have h12 : e 1 ≠ e 2 := fun eq ↦ by simpa using e.injective eq
  rcases lt_or_gt_of_ne h01 with h01 | h10 <;>
    rcases lt_or_gt_of_ne h02 with h02 | h20 <;>
    rcases lt_or_gt_of_ne h12 with h12 | h21
  · exact h' _ _ _ h01 h12
  · rw [det3_swap23, h' _ _ _ h02 h21, neg_zero]
  · exfalso; omega
  · rw [det3_swap23, det3_swap12, h' _ _ _ h20 h01, neg_zero, neg_zero]
  · rw [det3_swap12, h' _ _ _ h10 h02, neg_zero]
  · exfalso; omega
  · rw [det3_swap12, det3_swap23, h' _ _ _ h12 h20, neg_zero, neg_zero]
  · rw [det3_swap12, det3_swap23, det3_swap12, h' _ _ _ h21 h10, neg_zero, neg_zero, neg_zero]

/-- **Exact `ℚ`-span characterization by `3 × 3` minors** for distinct basis rows `i ≠ j`. -/
theorem sixDelQ_mem_span_two_iff_minor3Int {i j k : Fin 35} (hij : i ≠ j) :
    sixDelQ k ∈ Submodule.span ℚ {sixDelQ i, sixDelQ j} ↔
      ∀ a b c : Fin 5, a < b → b < c → minor3Int i j k a b c = 0 := by
  have hdet_cast : ∀ a b c : Fin 5,
      ((Matrix.of ![sixDelQ i, sixDelQ j, sixDelQ k]).submatrix id ![a, b, c]).det =
        (minor3Int i j k a b c : ℚ) := fun a b c ↦ by
    have hmat : (Matrix.of ![sixDelQ i, sixDelQ j, sixDelQ k]).submatrix id ![a, b, c] =
        (Matrix.of fun r s : Fin 3 ↦ (![sixDel i, sixDel j, sixDel k] r) (![a, b, c] s)).map
          (Int.castRingHom ℚ) := by
      ext r s; fin_cases r <;> simp [sixDelQ_def]
    rw [hmat, minor3Int_def, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    rfl
  rw [mem_span_pair_iff_forall_det_eq_zero (sixDelQ_two_linearIndependent hij)]
  simp only [hdet_cast, Int.cast_eq_zero]

/-- **Exact mod-101 span criterion (`M-prop:six-classification`)**: because every `3 × 3` minor
has absolute value `≤ 48 < 101`, `sixDelQ k` lies in `span ℚ {sixDelQ i, sixDelQ j}` iff all
`10` `3 × 3` minors vanish modulo `101`. -/
theorem sixDelQ_mem_span_two_iff_minor3_zmod101 {i j k : Fin 35} (hij : i ≠ j) :
    sixDelQ k ∈ Submodule.span ℚ {sixDelQ i, sixDelQ j} ↔
      ∀ a b c : Fin 5, a < b → b < c → (minor3Int i j k a b c : ZMod 101) = 0 := by
  rw [sixDelQ_mem_span_two_iff_minor3Int hij]
  refine forall₅_congr fun a b c _ _ ↦ ?_
  rw [minor3Int_def]
  exact det_eq_zero_iff_zmod101 fun r s ↦ by fin_cases r <;> simp [abs_sixDel_le_two]

/-- For a rank-one span `{sixDelQ i}`, no other hyperplane row lies in the span. -/
theorem sixDelQ_mem_span_singleton_iff (i k : Fin 35) :
    sixDelQ k ∈ Submodule.span ℚ {sixDelQ i} ↔ k = i := by
  rw [Submodule.mem_span_singleton]
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun h ↦ ⟨1, by simp [h]⟩⟩
  by_contra hki; exact sixDelQ_not_smul (Ne.symm hki) c hc.symm

end Mod101Minors

end Papers.arxiv_2609_08915
