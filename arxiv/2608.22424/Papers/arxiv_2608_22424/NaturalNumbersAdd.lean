module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Patrick Cégielski and Irène Guessarian,
"Preorder Preservation versus Congruence Preservation", arXiv:2608.22424 (v1),
https://arxiv.org/abs/2608.22424. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See Papers/arxiv_2608_22424/README.md. -/

public import Mathlib.Order.Sublattice
public import Papers.arxiv_2608_22424.FryingPan
public import Papers.arxiv_2608_22424.GeneralLattices

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Recognizability, Kleene Regularity, and Inverse-Preimage Lattices on `ℕ`
Section 1 (`\label{thm origin}`, Footnote 1) and Section 4.5 of Cégielski–Guessarian
(`arXiv:2608.22424v1`),
under standard Lean axioms. -/

public section

namespace Papers.arxiv_2608_22424

open FirstOrder FirstOrder.Language

/-! ### Section 4.5 & Footnote 1: Eventually periodic, recognizable, and regular subsets of `ℕ` -/

/-- Eventually periodic `L : Set ℕ` (`F ∪ (R + kℕ)` with `F < a` and `R ⊆ [a, a + k)`). -/
def IsEventuallyPeriodicNat (L : Set ℕ) : Prop :=
  ∃ (a : ℕ) (k : ℕ+) (F R : Set ℕ), (∀ x ∈ F, x < a) ∧ (∀ x ∈ R, a ≤ x ∧ x < a + k) ∧
    L = F ∪ { x : ℕ | ∃ r ∈ R, ∃ m : ℕ, x = r + k * m }

theorem isEventuallyPeriodicNat_def (L : Set ℕ) : IsEventuallyPeriodicNat L =
    (∃ (a : ℕ) (k : ℕ+) (F R : Set ℕ), (∀ x ∈ F, x < a) ∧ (∀ x ∈ R, a ≤ x ∧ x < a + k) ∧
      L = F ∪ { x : ℕ | ∃ r ∈ R, ∃ m : ℕ, x = r + k * m }) := by rfl

@[simp, grind =] theorem isEventuallyPeriodicNat_iff {L : Set ℕ} :
    IsEventuallyPeriodicNat L ↔ ∃ (a : ℕ) (k : ℕ+) (F R : Set ℕ),
      (∀ x ∈ F, x < a) ∧ (∀ x ∈ R, a ≤ x ∧ x < a + k) ∧
      L = F ∪ { x : ℕ | ∃ r ∈ R, ∃ m : ℕ, x = r + k * m } := by rfl

private theorem periodic_mul {C : Set ℕ} {a : ℕ} {k : ℕ+}
    (hC : ∀ x ≥ a, x ∈ C ↔ x + k ∈ C) (m x : ℕ) (hx : a ≤ x) : x ∈ C ↔ x + k * m ∈ C := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ, ← Nat.add_assoc]; exact ih.trans (hC _ (by omega))

private theorem mem_iff_of_ep_modEq {L F R : Set ℕ} {a : ℕ} {k : ℕ+}
    (hF : ∀ x ∈ F, x < a) (hR : ∀ x ∈ R, a ≤ x ∧ x < a + k)
    (hL : L = F ∪ { x : ℕ | ∃ r ∈ R, ∃ m : ℕ, x = r + k * m })
    {x y : ℕ} (hx : a ≤ x) (hy : a ≤ y) (hmod : x ≡ y [MOD k]) : x ∈ L ↔ y ∈ L := by
  have tail : ∀ z, a ≤ z → (z ∈ L ↔ ∃ r ∈ R, z ≡ r [MOD k]) := fun z hz ↦ by
    rw [hL]; refine ⟨fun h ↦ h.elim (fun h1 ↦ absurd (hF z h1) (Nat.not_lt_of_ge hz))
      fun ⟨r, hrR, _, hm⟩ ↦ hm ▸ ⟨r, hrR, by simp [Nat.ModEq]⟩, fun ⟨r, hrR, hzr⟩ ↦
      Or.inr ⟨r, hrR, (z - a) / k, by
        have := hR r hrR; have hd := Nat.mod_add_div (z - a) k
        have h1 : a + (z - a) ≡ a + (r - a) [MOD k] := by
          rwa [Nat.add_sub_of_le hz, Nat.add_sub_of_le this.1]
        rw [Nat.ModEq.add_left_cancel' a h1, Nat.mod_eq_of_lt (by omega)] at hd; omega⟩⟩
  rw [tail x hx, tail y hy]; exact exists_congr fun _ ↦ and_congr_right fun _ ↦
    ⟨hmod.symm.trans, hmod.trans⟩

/-- A subset `L : Set ℕ` is eventually periodic iff `∃ a k, ∀ x ≥ a, x ∈ L ↔ x + k ∈ L`. -/
theorem isEventuallyPeriodicNat_iff_periodic (L : Set ℕ) :
    IsEventuallyPeriodicNat L ↔ ∃ (a : ℕ) (k : ℕ+), ∀ x : ℕ, a ≤ x → (x ∈ L ↔ x + k ∈ L) := by
  refine ⟨fun ⟨a, k, F, R, hF, hR, hL⟩ ↦ ⟨a, k, fun x hx ↦ mem_iff_of_ep_modEq hF hR hL hx
      (le_trans hx (Nat.le_add_right _ _)) (by simp [Nat.ModEq])⟩, fun ⟨a, k, hper⟩ ↦ ?_⟩
  refine ⟨a, k, { x ∈ L | x < a }, { x ∈ L | a ≤ x ∧ x < a + k }, fun _ h ↦ h.2, fun _ h ↦ h.2,
    Set.ext fun x ↦ ?_⟩
  simp only [Set.mem_union, Set.mem_ofPred_eq]
  refine ⟨fun hxL ↦ if hxa : x < a then Or.inl ⟨hxL, hxa⟩ else ?_, fun h ↦ h.elim (·.1)
    fun ⟨r, ⟨hrL, har, _⟩, m, heq⟩ ↦ heq ▸ (periodic_mul hper m r har).mp hrL⟩
  have hx_eq : x = a + (x - a) % k + k * ((x - a) / k) := by
    have := Nat.mod_add_div (x - a) k; omega
  exact Or.inr ⟨_, ⟨(periodic_mul hper ((x - a) / k) _ (Nat.le_add_right _ _)).mpr
    (hx_eq ▸ hxL), Nat.le_add_right _ _, Nat.add_lt_add_left (Nat.mod_lt _ k.pos) a⟩, _, hx_eq⟩

private theorem isEventuallyPeriodicNat_of_finite {S : Set ℕ} (hS : S.Finite) :
    IsEventuallyPeriodicNat S :=
  let ⟨M, hM⟩ := hS.bddAbove
  (isEventuallyPeriodicNat_iff_periodic S).mpr ⟨M + 1, 1, fun _ _ ↦
    iff_of_false (fun h ↦ by have := hM h; omega) (fun h ↦ by have := hM h; omega)⟩

private theorem isEventuallyPeriodicNat_union {A B : Set ℕ}
    (hA : IsEventuallyPeriodicNat A) (hB : IsEventuallyPeriodicNat B) :
    IsEventuallyPeriodicNat (A ∪ B) := by
  obtain ⟨a₁, k₁, hk₁⟩ := (isEventuallyPeriodicNat_iff_periodic A).mp hA
  obtain ⟨a₂, k₂, hk₂⟩ := (isEventuallyPeriodicNat_iff_periodic B).mp hB
  refine (isEventuallyPeriodicNat_iff_periodic (A ∪ B)).mpr ⟨max a₁ a₂, k₁ * k₂, fun x hx ↦ ?_⟩
  have hk_eq : (↑(k₁ * k₂) : ℕ) = k₂ * k₁ := (PNat.mul_coe k₁ k₂).trans (mul_comm _ _)
  exact or_congr (periodic_mul hk₁ k₂ x (le_trans (le_max_left _ _) hx))
    (hk_eq ▸ periodic_mul hk₂ k₁ x (le_trans (le_max_right _ _) hx))

private theorem isEventuallyPeriodicNat_add {A B : Set ℕ}
    (hA : IsEventuallyPeriodicNat A) (hB : IsEventuallyPeriodicNat B) :
    IsEventuallyPeriodicNat { z : ℕ | ∃ x ∈ A, ∃ y ∈ B, z = x + y } := by
  obtain ⟨a₁, k₁, hk₁⟩ := (isEventuallyPeriodicNat_iff_periodic A).mp hA
  obtain ⟨a₂, k₂, hk₂⟩ := (isEventuallyPeriodicNat_iff_periodic B).mp hB
  let k : ℕ+ := k₁ * k₂
  have hkA : ∀ x ≥ a₁, x ∈ A ↔ x + k ∈ A := fun x hx ↦ periodic_mul hk₁ k₂ x hx
  have hkB : ∀ y ≥ a₂, y ∈ B ↔ y + k ∈ B := fun y hy ↦
    ((PNat.mul_coe k₁ k₂).trans (mul_comm _ _)) ▸ periodic_mul hk₂ k₁ y hy
  refine (isEventuallyPeriodicNat_iff_periodic _).mpr ⟨a₁ + a₂ + k, k, fun z _ ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨x, hxA, y, hyB, rfl⟩
    exact if h : a₁ ≤ x then ⟨x + k, (hkA x h).mp hxA, y, hyB, by omega⟩
      else ⟨x, hxA, y + k, (hkB y (by omega)).mp hyB, by omega⟩
  · rintro ⟨x, hxA, y, hyB, heq⟩
    exact if h : a₁ + k ≤ x then ⟨x - k, (hkA _ (by omega)).mpr (by rwa [Nat.sub_add_cancel
      (by omega)]), y, hyB, by omega⟩ else ⟨x, hxA, y - k, (hkB _ (by omega)).mpr
      (by rwa [Nat.sub_add_cancel (by omega)]), by omega⟩

/-- `L : Set ℕ` is eventually periodic iff it is a finite set union finitely many `r + kℕ`. -/
theorem isEventuallyPeriodicNat_iff_finite_union_coset (L : Set ℕ) :
    IsEventuallyPeriodicNat L ↔ ∃ (F : Finset ℕ) (P : Finset (ℕ × ℕ+)),
      L = (F : Set ℕ) ∪ { x : ℕ | ∃ p ∈ P, ∃ m : ℕ, x = p.1 + p.2 * m } := by
  classical
  constructor
  · rintro ⟨a, k, F, R, hF, hR, rfl⟩
    have hR_fin : R.Finite := (Set.finite_lt_nat (a + k)).subset fun x hx ↦ (hR x hx).2
    exact ⟨((Set.finite_lt_nat a).subset hF).toFinset, hR_fin.toFinset.image (·, k),
      Set.ext fun x ↦ by simp [hR_fin.mem_toFinset]⟩
  · rintro ⟨F, P, rfl⟩
    refine isEventuallyPeriodicNat_union (isEventuallyPeriodicNat_of_finite F.finite_toSet) ?_
    induction P using Finset.induction with
    | empty => simpa using isEventuallyPeriodicNat_of_finite Set.finite_empty
    | @insert p P _ ih =>
      have heq : { x : ℕ | ∃ q ∈ insert p P, ∃ m : ℕ, x = q.1 + q.2 * m } =
          { x : ℕ | ∃ m : ℕ, x = p.1 + p.2 * m } ∪
            { x : ℕ | ∃ q ∈ P, ∃ m : ℕ, x = q.1 + q.2 * m } := by
        ext x; simp [Finset.mem_insert, or_and_right, exists_or]
      rw [heq]; exact isEventuallyPeriodicNat_union ⟨p.1, p.2, ∅, {p.1}, fun _ h ↦ h.elim,
        fun _ hr ↦ hr ▸ ⟨le_rfl, Nat.lt_add_of_pos_right p.2.pos⟩, by ext; simp⟩ ih

/-- Characterization of `addLanguage`-recognizability on `ℕ`. -/
theorem isRecognizable_addLanguage_nat_iff_isEventuallyPeriodicNat (L : Set ℕ) :
    IsRecognizable addLanguage L ↔ IsEventuallyPeriodicNat L := by
  constructor
  · intro hrec; obtain ⟨c, hfin, hsat⟩ := isRecognizable_iff_exists_finiteIndex_saturated.mp hrec
    rcases addLanguage_congruence_eq_bot_or_fryingPan c with rfl | ⟨a, k, rfl⟩
    · rw [hasFiniteIndex_iff] at hfin
      let _ := Finite.of_injective (Congruence.quotMk (⊥ : addLanguage.Congruence ℕ))
        fun _ _ h ↦ Congruence.bot_rel.mp (Congruence.quotMk_eq_iff.mp h)
      exact False.elim (not_finite ℕ)
    refine (isEventuallyPeriodicNat_iff_periodic L).mpr ⟨a, k, fun x hx ↦ ?_⟩
    have hrel : fryingPanCongAdd a k x (x + k) := fryingPanCongAdd_rel.mpr (fryingPanRel_iff.mpr
      (Or.inr ⟨hx, le_trans hx (Nat.le_add_right _ _), by simp [Nat.ModEq]⟩))
    exact ⟨fun h ↦ isRelSaturated_iff.mp hsat h hrel,
      fun h ↦ isRelSaturated_iff.mp hsat h ((fryingPanCongAdd a k).symm hrel)⟩
  · rintro ⟨a, k, F, R, hF, hR, hL⟩
    refine isRecognizable_of_hom (fryingPanAddHom a k)
      (T := { z : FryingPan a k | z.val.1 ∈ L }) (Set.ext fun x ↦ ?_)
    simp only [Set.mem_preimage, coe_fryingPanAddHom, Set.mem_ofPred_eq, fryingPanMap_val]
    exact (fryingPanRel_iff.mp (fryingPanRel_fryingPanClamp a k x)).elim (fun h ↦ h ▸ Iff.rfl)
      fun ⟨hax, hay, hmod⟩ ↦ mem_iff_of_ep_modEq hF hR hL hax hay hmod

/-- Three-way characterization of recognizable subsets of `ℕ`. -/
theorem isRecognizable_nat_tfae (L : Set ℕ) : List.TFAE [IsRecognizable addLanguage L,
    IsRecognizable addMulLanguage L, IsEventuallyPeriodicNat L] := by
  tfae_have 1 ↔ 2 := (isRecognizable_addMulLanguage_nat_iff L).symm
  tfae_have 1 ↔ 3 := isRecognizable_addLanguage_nat_iff_isEventuallyPeriodicNat L; tfae_finish

/-- Characterization of `succLanguage`-recognizability on `ℕ`. -/
theorem isRecognizable_succLanguage_nat_iff_isEventuallyPeriodicNat (L : Set ℕ) :
    IsRecognizable succLanguage L ↔ IsEventuallyPeriodicNat L := by
  rw [← isRecognizable_addLanguage_nat_iff_succ,
    isRecognizable_addLanguage_nat_iff_isEventuallyPeriodicNat]

/-- Additive Kleene star `A*` of `A : Set ℕ`: all finite sums of elements of `A`. -/
def natAddStar (A : Set ℕ) : Set ℕ := { n : ℕ | ∃ xs : List ℕ, (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n }

theorem natAddStar_def (A : Set ℕ) :
    natAddStar A = { n : ℕ | ∃ xs : List ℕ, (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n } := by rfl

@[simp, grind =] theorem mem_natAddStar {A : Set ℕ} {n : ℕ} :
    n ∈ natAddStar A ↔ ∃ xs : List ℕ, (∀ x ∈ xs, x ∈ A) ∧ xs.sum = n := by rfl

/-- Regular subsets of `ℕ` generated by `∅`, `{n}`, `∪`, `+`, and `natAddStar` (Footnote 1). -/
inductive IsRegularNat : Set ℕ → Prop
  /-- The empty set is regular. -/ | empty : IsRegularNat ∅
  /-- Every singleton `{n}` is regular. -/ | singleton (n : ℕ) : IsRegularNat {n}
  /-- Regular sets are closed under `∪`. -/ | union {A B : Set ℕ} :
      IsRegularNat A → IsRegularNat B → IsRegularNat (A ∪ B)
  /-- Regular sets are closed under `+`. -/ | add {A B : Set ℕ} :
      IsRegularNat A → IsRegularNat B → IsRegularNat { z : ℕ | ∃ x ∈ A, ∃ y ∈ B, z = x + y }
  /-- Regular sets are closed under `natAddStar`. -/ | star {A : Set ℕ} :
      IsRegularNat A → IsRegularNat (natAddStar A)

private lemma add_mem_natAddStar {A : Set ℕ} {x y : ℕ} (hx : x ∈ natAddStar A)
    (hy : y ∈ natAddStar A) : x + y ∈ natAddStar A := by
  rcases hx with ⟨xs, hxs, rfl⟩; rcases hy with ⟨ys, hys, rfl⟩
  exact ⟨xs ++ ys, fun z hz ↦ (List.mem_append.mp hz).elim (hxs z) (hys z), List.sum_append⟩

private lemma mul_mem_natAddStar {A : Set ℕ} (k : ℕ) {x : ℕ} (hx : x ∈ natAddStar A) :
    k * x ∈ natAddStar A :=
  Nat.rec ⟨[], by simp⟩ (fun _ ih ↦ Nat.succ_mul _ _ ▸ add_mem_natAddStar ih hx) k

private theorem isEventuallyPeriodicNat_natAddStar (A : Set ℕ) :
    IsEventuallyPeriodicNat (natAddStar A) := by
  classical
  by_cases hall0 : ∀ x ∈ natAddStar A, x = 0
  · exact (isEventuallyPeriodicNat_iff_periodic _).mpr ⟨1, 1, fun x _ ↦
      iff_of_false (fun h ↦ by have := hall0 x h; omega) (fun h ↦ by have := hall0 _ h; omega)⟩
  · push Not at hall0; obtain ⟨x₀, hx₀, hx₀_ne⟩ := hall0
    have hex : ∃ d, 0 < d ∧ ∃ u v, u ∈ natAddStar A ∧ v ∈ natAddStar A ∧ v + d = u :=
      ⟨x₀, Nat.pos_of_ne_zero hx₀_ne, x₀, 0, hx₀, ⟨[], by simp, rfl⟩, Nat.zero_add x₀⟩
    let g := Nat.find hex; obtain ⟨hg_pos, u, v, hu, hv, huv⟩ := Nat.find_spec hex
    change 0 < g at hg_pos; change v + g = u at huv
    have hg_dvd : ∀ s ∈ natAddStar A, g ∣ s := fun s hs ↦ Nat.dvd_of_mod_eq_zero (by
      by_contra hrem
      have hm : s / g * u = s / g * v + g * (s / g) := by rw [← huv]; ring
      have heq : s / g * u + s % g = s + s / g * v := by linarith [Nat.div_add_mod s g]
      exact Nat.find_min hex (Nat.mod_lt s hg_pos) ⟨Nat.pos_of_ne_zero hrem, s + s / g * v,
        s / g * u, add_mem_natAddStar hs (mul_mem_natAddStar _ hv), mul_mem_natAddStar _ hu, heq⟩)
    obtain ⟨q, hqv⟩ := hg_dvd v hv; have hu_eq : u = (q + 1) * g := by linarith
    have hmul_mem : ∀ x, q * v ≤ x → g ∣ x → x ∈ natAddStar A := fun x hax ⟨n, hxn⟩ ↦ by
      subst hxn; rcases Nat.eq_zero_or_pos q with rfl | hq_pos
      · rw [mul_comm, show g = u by linarith]; exact mul_mem_natAddStar n hu
      · have hqn : q * q ≤ n := Nat.le_of_mul_le_mul_right
          (by linarith [show q * v = q * q * g by rw [hqv]; ring]) hg_pos
        have h1 : g * n = g * (q * (n / q - n % q + n % q) + n % q) := by
          rw [Nat.sub_add_cancel (le_trans (le_of_lt (Nat.mod_lt n hq_pos))
            ((Nat.le_div_iff_mul_le hq_pos).mpr hqn)), Nat.div_add_mod]
        exact (show g * n = (n / q - n % q) * v + n % q * u by rw [h1, hqv, hu_eq]; ring) ▸
          add_mem_natAddStar (mul_mem_natAddStar _ hv) (mul_mem_natAddStar _ hu)
    refine (isEventuallyPeriodicNat_iff_periodic _).mpr ⟨q * v, ⟨g, hg_pos⟩, fun x hx ↦
      ⟨fun h ↦ hmul_mem _ (le_trans hx (Nat.le_add_right _ _)) (dvd_add (hg_dvd x h) dvd_rfl),
        fun h ↦ hmul_mem x hx ((Nat.dvd_add_left dvd_rfl).mp (hg_dvd _ h))⟩⟩

/-- Every `IsRegularNat` set is eventually periodic. -/
theorem IsRegularNat.isEventuallyPeriodicNat {L : Set ℕ} (hL : IsRegularNat L) :
    IsEventuallyPeriodicNat L :=
  hL.rec (isEventuallyPeriodicNat_of_finite Set.finite_empty)
    (fun n ↦ isEventuallyPeriodicNat_of_finite (Set.finite_singleton n))
    (fun _ _ ↦ isEventuallyPeriodicNat_union) (fun _ _ ↦ isEventuallyPeriodicNat_add)
    fun _ _ ↦ isEventuallyPeriodicNat_natAddStar _

/-- Every finite subset of `ℕ` is regular (`IsRegularNat`). -/
theorem isRegularNat_of_finite {L : Set ℕ} (hL : L.Finite) : IsRegularNat L := by
  induction L, hL using Set.Finite.induction_on with
  | empty => exact .empty
  | @insert x _ _ _ ih => rw [Set.insert_eq]; exact .union (.singleton x) ih

/-- Every eventually periodic subset of `ℕ` is regular (`IsRegularNat`). -/
theorem IsEventuallyPeriodicNat.isRegularNat {L : Set ℕ} (hL : IsEventuallyPeriodicNat L) :
    IsRegularNat L := by
  obtain ⟨a, k, F, R, hF, hR, rfl⟩ := hL
  have hstar : natAddStar {k.1} = { y : ℕ | ∃ m : ℕ, y = k * m } := Set.ext fun y ↦
    ⟨fun ⟨xs, hxs, hsum⟩ ↦ ⟨xs.length, by
        rw [← hsum, congrArg List.sum (List.eq_replicate_iff.mpr ⟨rfl, hxs⟩),
          List.sum_replicate, smul_eq_mul, mul_comm]; rfl⟩,
      fun ⟨m, hm⟩ ↦ ⟨List.replicate m k.1, fun _ hz ↦ (List.mem_replicate.mp hz).2,
        by rw [hm, List.sum_replicate, smul_eq_mul, mul_comm]; rfl⟩⟩
  have heq : { x : ℕ | ∃ r ∈ R, ∃ m : ℕ, x = r + k * m } =
      { z : ℕ | ∃ r ∈ R, ∃ y ∈ natAddStar {k.1}, z = r + y } := by
    rw [hstar]; exact Set.ext fun x ↦ ⟨fun ⟨r, hr, m, hm⟩ ↦ ⟨r, hr, k * m, ⟨m, rfl⟩, hm⟩,
      fun ⟨r, hr, _, ⟨m, rfl⟩, hx⟩ ↦ ⟨r, hr, m, hx⟩⟩
  exact heq ▸ .union (isRegularNat_of_finite ((Set.finite_lt_nat a).subset hF))
    (.add (isRegularNat_of_finite ((Set.finite_lt_nat (a + k)).subset fun x hx ↦ (hR x hx).2))
      (.star (.singleton k.1)))

/-- Kleene's theorem on `⟨ℕ; +⟩` (`IsRegularNat ↔ IsEventuallyPeriodicNat`). -/
theorem isRegularNat_iff_isEventuallyPeriodicNat (L : Set ℕ) :
    IsRegularNat L ↔ IsEventuallyPeriodicNat L :=
  ⟨IsRegularNat.isEventuallyPeriodicNat, IsEventuallyPeriodicNat.isRegularNat⟩

/-- Kleene's theorem on `⟨ℕ; +⟩` (Footnote 1). -/
theorem isRegularNat_iff_isRecognizable (L : Set ℕ) :
    IsRegularNat L ↔ IsRecognizable addLanguage L :=
  (isRegularNat_iff_isEventuallyPeriodicNat L).trans
    (isRecognizable_addLanguage_nat_iff_isEventuallyPeriodicNat L).symm

/-- Every finite subset of `ℕ` is `addLanguage`-recognizable. -/
theorem isRecognizable_addLanguage_nat_of_finite {L : Set ℕ} (hL : L.Finite) :
    IsRecognizable addLanguage L :=
  (isRecognizable_addLanguage_nat_iff_isEventuallyPeriodicNat L).mpr
    (isEventuallyPeriodicNat_of_finite hL)

/-! ### Section 4.5 (Theorem `thm:ipl`): Bounded preimage lattices and constant-map erratum -/

/-- Constant map `x ↦ 5` on `ℕ`, witnessing the bounded-lattice erratum in `\label{thm:ipl}`. -/
def constFive : ℕ → ℕ := fun _ ↦ 5

theorem constFive_def : constFive = fun _ ↦ 5 := by rfl
@[simp, grind =] theorem constFive_apply (x : ℕ) : constFive x = 5 := by rfl

theorem isClosedPreimage_preimageLattice_constFive (L : Set ℕ) :
    IsClosedPreimage constFive (preimageLattice addLanguage L : Set (Set ℕ)) :=
  isClosedPreimage_iff.mpr fun X _ ↦ by
    by_cases h5 : 5 ∈ X
    · exact (by ext; simp [h5] : constFive ⁻¹' X = Set.univ) ▸ (preimageLattice _ L).top_mem
    · exact (by ext; simp [h5] : constFive ⁻¹' X = ∅) ▸ (preimageLattice _ L).bot_mem

/-- Erratum witness for `\label{thm:ipl}` (and bounded readings of `\label{thm:ipl1}`). -/
theorem thm_ipl_constant_counterexample : Monotone constFive ∧
    IsUnaryCongPreserving addLanguage constFive ∧
    (∀ L : Set ℕ, constFive ⁻¹' L ∈ preimageLattice addLanguage L) ∧
    (∀ L : Set ℕ, IsClosedPreimage constFive (preimageLattice addLanguage L : Set (Set ℕ))) ∧
    (¬ ∀ x : ℕ, x ≤ constFive x) :=
  ⟨fun _ _ _ ↦ le_rfl, isUnaryCongPreserving_iff.mpr fun c _ _ _ ↦ c.refl 5,
    fun L ↦ isClosedPreimage_iff.mp (isClosedPreimage_preimageLattice_constFive L)
      (self_mem_preimageLattice _ L),
    isClosedPreimage_preimageLattice_constFive, fun h ↦ absurd (h 6) (by simp)⟩

private theorem le_of_mem_preimageLattice_singleton {f : ℕ → ℕ} {c : ℕ}
    (hmem : f ⁻¹' ({c} : Set ℕ) ∈ preimageLattice addLanguage {c})
    (hne : ∃ y : ℕ, f y ≠ c) {x : ℕ} (hx : f x = c) : x ≤ c := by
  obtain ⟨y, hy⟩ := hne; obtain ⟨F, hF, heq⟩ := mem_preimageLattice_iff_dnf.mp hmem
  obtain ⟨Γ, hΓF, hΓ⟩ := Set.mem_iUnion₂.mp (heq ▸ hx : x ∈ ⋃ Γ ∈ F, ⋂ γ ∈ Γ, γ ⁻¹' {c})
  rcases Γ.eq_empty_or_nonempty with rfl | ⟨γ, hγΓ⟩
  · exact absurd (heq.symm ▸ Set.mem_iUnion₂.mpr ⟨∅, hΓF, by simp⟩ : y ∈ f ⁻¹' {c}) hy
  · have hγc := Set.mem_iInter₂.mp hΓ γ hγΓ; have hfrz := hF Γ hΓF γ hγΓ
    rw [algFreezeClosure_addLanguage_nat] at hfrz; obtain ⟨n, rfl⟩ := hfrz
    change x + n = c at hγc; omega

private theorem overlinear_of_nonConst_forall_finite_preimageLattice {f : ℕ → ℕ}
    (hfnc : ¬ ∃ c : ℕ, ∀ x : ℕ, f x = c)
    (hlat : ∀ L : Set ℕ, L.Finite → f ⁻¹' L ∈ preimageLattice addLanguage L) :
    ∀ x : ℕ, x ≤ f x := fun x ↦
  le_of_mem_preimageLattice_singleton (hlat {f x} (Set.finite_singleton _))
    (by by_contra h; push Not at h; exact hfnc ⟨f x, h⟩) rfl

private theorem dvd_of_forall_finite_preimageLattice {f : ℕ → ℕ}
    (hlat : ∀ L : Set ℕ, L.Finite → f ⁻¹' L ∈ preimageLattice addLanguage L) :
    ∀ a b : ℕ, ((a : ℤ) - b) ∣ ((f a : ℤ) - f b) := by
  have aux : ∀ a b : ℕ, a < b → ((a : ℤ) - b) ∣ ((f a : ℤ) - f b) := fun a b hab ↦ by
    let k := b - a; let L : Set ℕ := { y : ℕ | y ≤ f b ∧ y ≡ f b [MOD k] }
    obtain ⟨F, hF, heq⟩ := mem_preimageLattice_iff_dnf.mp
      (hlat L ((Set.finite_le_nat (f b)).subset fun _ hy ↦ hy.1))
    have hb' : b ∈ ⋃ Γ ∈ F, ⋂ γ ∈ Γ, γ ⁻¹' L := heq ▸ ⟨le_rfl, Nat.ModEq.refl (f b)⟩
    simp only [Set.mem_iUnion, Set.mem_iInter] at hb'; obtain ⟨Γ, hΓF, hΓmem⟩ := hb'
    have ha : a ∈ f ⁻¹' L := heq.symm ▸ Set.mem_iUnion₂.mpr ⟨Γ, hΓF, Set.mem_iInter₂.mpr
      fun γ hγΓ ↦ by
        have hbm := hΓmem γ hγΓ; have hfrz := hF Γ hΓF γ hγΓ
        rw [algFreezeClosure_addLanguage_nat] at hfrz; obtain ⟨n, rfl⟩ := hfrz
        change b + n ≤ f b ∧ b + n ≡ f b [MOD k] at hbm
        have hshift : a + n + k = b + n := by dsimp only [k]; omega
        exact ⟨le_trans (by omega : a + n ≤ b + n) hbm.1,
          (show a + n ≡ a + n + k [MOD k] by simp [Nat.ModEq]).trans (hshift ▸ hbm.2)⟩⟩
    have hk : ((a : ℤ) - b) = -(k : ℤ) := by dsimp only [k]; omega
    rw [hk]; exact neg_dvd.mpr (Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr ha.2).symm)
  intro a b; rcases lt_trichotomy a b with h | rfl | h
  · exact aux a b h
  · simp
  · rw [← neg_sub (b : ℤ) a, ← neg_sub (f b : ℤ) (f a), neg_dvd, dvd_neg]; exact aux b a h

private theorem closed_preimageLattice_of_cp {f : ℕ → ℕ} (hfmono : Monotone f)
    (hcp : IsUnaryCongPreserving addLanguage f) {L : Set ℕ}
    (hrec : IsRecognizable addLanguage L) :
    IsClosedPreimage f (preimageLattice addLanguage L : Set (Set ℕ)) :=
  (preserves_finiteIndex_stablePreorder_iff_forall_preimageLattice_isClosedPreimage
    addLanguage f).mp ((isUnaryStablePreorderPreserving_addLanguage_nat_iff f).mpr
    ⟨hfmono, hcp⟩).preserves_finiteIndex_stablePreorder L hrec

/-- Repaired Variant A of Theorem `\label{thm:ipl}` for non-constant monotone `f : ℕ → ℕ`. -/
theorem thm_ipl_nonConst_tfae {f : ℕ → ℕ} (hfmono : Monotone f)
    (hfnc : ¬ ∃ c : ℕ, ∀ x : ℕ, f x = c) : List.TFAE
      [IsUnaryCongPreserving addLanguage f ∧ ∀ x : ℕ, x ≤ f x,
       ∀ L : Set ℕ, L.Finite → IsClosedPreimage f (preimageLattice addLanguage L : Set (Set ℕ)),
       ∀ L : Set ℕ, IsRecognizable addLanguage L →
         IsClosedPreimage f (preimageLattice addLanguage L : Set (Set ℕ))] := by
  tfae_have 1 → 3 := fun ⟨hcp, _⟩ _ hrec ↦ closed_preimageLattice_of_cp hfmono hcp hrec
  tfae_have 3 → 2 := fun h L hL ↦ h L (isRecognizable_addLanguage_nat_of_finite hL)
  tfae_have 2 → 1 := fun h ↦ by
    have hmem : ∀ L : Set ℕ, L.Finite → f ⁻¹' L ∈ preimageLattice addLanguage L :=
      fun L hL ↦ isClosedPreimage_iff.mp (h L hL) (self_mem_preimageLattice addLanguage L)
    have hover := overlinear_of_nonConst_forall_finite_preimageLattice hfnc hmem
    exact ⟨(isUnaryCongPreserving_addLanguage_nat_iff f).mpr
      ⟨dvd_of_forall_finite_preimageLattice hmem, Or.inr hover⟩, hover⟩
  tfae_finish

/-- Membership formulation of Variant A of Theorem `\label{thm:ipl}` for non-constant `f`. -/
theorem thm_ipl_nonConst_mem_iff {f : ℕ → ℕ} (hfmono : Monotone f)
    (hfnc : ¬ ∃ c : ℕ, ∀ x : ℕ, f x = c) :
    (IsUnaryCongPreserving addLanguage f ∧ ∀ x : ℕ, x ≤ f x) ↔ (∀ L : Set ℕ,
      IsRecognizable addLanguage L → f ⁻¹' L ∈ preimageLattice addLanguage L) := by
  have h13 := (thm_ipl_nonConst_tfae hfmono hfnc).out 1 3
  have h21 := (thm_ipl_nonConst_tfae hfmono hfnc).out 2 1
  exact ⟨fun h L hr ↦ isClosedPreimage_iff.mp (h13.mp h L hr) (self_mem_preimageLattice _ L),
    fun h ↦ h21.mp fun L hL ↦ isClosedPreimage_iff.mpr fun X hX ↦ preimageLattice_le hX
      (fun _ ↦ isClosedPreimage_preimageLattice addLanguage L)
      (h X ((isRecognizable_addLanguage_nat_of_finite hL).of_mem_preimageLattice hX))⟩

/-- Variant B of `\label{thm:ipl}` for all `Monotone f : ℕ → ℕ`, dropping `∀ x, x ≤ f x`. -/
theorem thm_ipl_monotone_tfae {f : ℕ → ℕ} (hfmono : Monotone f) : List.TFAE
      [IsUnaryCongPreserving addLanguage f,
       ∀ L : Set ℕ, L.Finite → IsClosedPreimage f (preimageLattice addLanguage L : Set (Set ℕ)),
       ∀ L : Set ℕ, IsRecognizable addLanguage L →
         IsClosedPreimage f (preimageLattice addLanguage L : Set (Set ℕ))] := by
  tfae_have 1 → 3 := fun hcp _ hrec ↦ closed_preimageLattice_of_cp hfmono hcp hrec
  tfae_have 3 → 2 := fun h L hL ↦ h L (isRecognizable_addLanguage_nat_of_finite hL)
  tfae_have 2 → 1 := fun h ↦ by
    by_cases hc : ∃ c : ℕ, ∀ x : ℕ, f x = c
    · obtain ⟨c, hc⟩ := hc
      exact isUnaryCongPreserving_iff.mpr fun c' _ _ _ ↦ by rw [hc, hc]; exact c'.refl c
    · have h21 := (thm_ipl_nonConst_tfae hfmono hc).out 2 1; exact (h21.mp h).1
  tfae_finish

/-- Variant B of `\label{thm:ipl}` with `(∃ c, ∀ x, f x = c) ∨ ∀ x, x ≤ f x`. -/
theorem thm_ipl_monotone_weakened_iff {f : ℕ → ℕ} (hfmono : Monotone f) :
    (IsUnaryCongPreserving addLanguage f ∧ ((∃ c : ℕ, ∀ x : ℕ, f x = c) ∨ ∀ x : ℕ, x ≤ f x)) ↔
      (∀ L : Set ℕ, IsRecognizable addLanguage L →
        IsClosedPreimage f (preimageLattice addLanguage L : Set (Set ℕ))) :=
  have h13 := (thm_ipl_monotone_tfae hfmono).out 1 3
  ⟨fun h ↦ h13.mp h.1, fun h ↦
    ⟨h13.mpr h, ((isUnaryCongPreserving_addLanguage_nat_iff f).mp (h13.mpr h)).2⟩⟩

/-! ### Section 1 (Theorems `thm origin` and `thm:ipl1`): Unbounded preimage sublattices -/

/-- Smallest `Sublattice (Set ℕ)` containing `L` closed under `(· + 1) ⁻¹' ·`. -/
def decrementSublatticeClosure (L : Set ℕ) : Sublattice (Set ℕ) := sInf { 𝔏 : Sublattice (Set ℕ) |
  L ∈ 𝔏 ∧ IsClosedPreimage (fun x : ℕ ↦ x + 1) (𝔏 : Set (Set ℕ)) }

theorem decrementSublatticeClosure_def (L : Set ℕ) : decrementSublatticeClosure L = sInf
    { 𝔏 : Sublattice (Set ℕ) | L ∈ 𝔏 ∧ IsClosedPreimage (fun x : ℕ ↦ x + 1) (𝔏 : Set (Set ℕ)) } :=
  by rfl

@[simp, grind =] theorem mem_decrementSublatticeClosure {L X : Set ℕ} :
    X ∈ decrementSublatticeClosure L ↔ ∀ 𝔏 : Sublattice (Set ℕ),
      L ∈ 𝔏 → IsClosedPreimage (fun x : ℕ ↦ x + 1) (𝔏 : Set (Set ℕ)) → X ∈ 𝔏 := by
  simp [decrementSublatticeClosure_def, Sublattice.mem_sInf]

theorem self_mem_decrementSublatticeClosure (L : Set ℕ) :
    L ∈ decrementSublatticeClosure L := mem_decrementSublatticeClosure.mpr fun _ hL _ ↦ hL

theorem preimage_succ_mem_decrementSublatticeClosure {L X : Set ℕ}
    (hX : X ∈ decrementSublatticeClosure L) :
    (fun x : ℕ ↦ x + 1) ⁻¹' X ∈ decrementSublatticeClosure L :=
  mem_decrementSublatticeClosure.mpr fun _ hL hcl ↦
    isClosedPreimage_iff.mp hcl (mem_decrementSublatticeClosure.mp hX _ hL hcl)

theorem decrementSublatticeClosure_le {L : Set ℕ} {𝔏 : Sublattice (Set ℕ)} (hL : L ∈ 𝔏)
    (hcl : IsClosedPreimage (fun x : ℕ ↦ x + 1) (𝔏 : Set (Set ℕ))) :
    decrementSublatticeClosure L ≤ 𝔏 := fun _ hX ↦ mem_decrementSublatticeClosure.mp hX 𝔏 hL hcl

theorem decrementSublatticeClosure_subset_preimageLattice (L : Set ℕ) :
    (decrementSublatticeClosure L : Set (Set ℕ)) ⊆ preimageLattice addLanguage L :=
  decrementSublatticeClosure_le (𝔏 := (preimageLattice addLanguage L).toSublattice)
    (self_mem_preimageLattice _ L) (isClosedPreimage_iff.mpr fun _ hX ↦
      preimage_mem_preimageLattice (algFreezeClosure_addLanguage_nat ▸ ⟨1, rfl⟩) hX)

theorem isRegularNat_of_mem_decrementSublatticeClosure {L X : Set ℕ} (hL : IsRegularNat L)
    (hX : X ∈ decrementSublatticeClosure L) : IsRegularNat X :=
  (isRegularNat_iff_isRecognizable X).mpr (((isRegularNat_iff_isRecognizable L).mp
    hL).of_mem_preimageLattice (decrementSublatticeClosure_subset_preimageLattice L hX))

private def dnfUnboundedSublattice (L : Set ℕ) : Sublattice (Set ℕ) where
  carrier := { X : Set ℕ | ∃ F : Finset (Finset ℕ), F.Nonempty ∧ (∀ Γ ∈ F, Γ.Nonempty) ∧
    X = ⋃ Γ ∈ F, ⋂ n ∈ Γ, (fun y : ℕ ↦ y + n) ⁻¹' L }
  supClosed' _ hX _ hY := by
    classical
    rcases hX with ⟨F₁, h₁, hF₁, rfl⟩; rcases hY with ⟨F₂, h₂, hF₂, rfl⟩
    exact ⟨F₁ ∪ F₂, h₁.mono Finset.subset_union_left, fun Γ hΓ ↦ (Finset.mem_union.mp hΓ).elim
      (hF₁ Γ) (hF₂ Γ), Set.ext fun _ ↦ by simp [Finset.mem_union, or_and_right, exists_or]⟩
  infClosed' _ hX _ hY := by
    classical
    rcases hX with ⟨F₁, h₁, hF₁, rfl⟩; rcases hY with ⟨F₂, h₂, hF₂, rfl⟩
    refine ⟨(F₁ ×ˢ F₂).image (fun p ↦ p.1 ∪ p.2), (h₁.product h₂).image _, fun Γ hΓ ↦ by
        rcases Finset.mem_image.mp hΓ with ⟨⟨Γ₁, Γ₂⟩, hp, rfl⟩
        exact (hF₁ Γ₁ (Finset.mem_product.mp hp).1).mono Finset.subset_union_left,
      Set.ext fun _ ↦ ?_⟩
    simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_iInter, Set.mem_preimage,
      Finset.mem_image, Finset.mem_product, Prod.exists]
    exact ⟨fun ⟨⟨Γ₁, h₁, ha⟩, ⟨Γ₂, h₂, hb⟩⟩ ↦ ⟨Γ₁ ∪ Γ₂, ⟨Γ₁, Γ₂, ⟨h₁, h₂⟩, rfl⟩,
        fun n hn ↦ (Finset.mem_union.mp hn).elim (ha n) (hb n)⟩,
      fun ⟨_, ⟨Γ₁, Γ₂, ⟨h₁, h₂⟩, rfl⟩, h⟩ ↦
        ⟨⟨Γ₁, h₁, fun n hn ↦ h n (Finset.mem_union_left _ hn)⟩,
          ⟨Γ₂, h₂, fun n hn ↦ h n (Finset.mem_union_right _ hn)⟩⟩⟩

private lemma finset_biUnion_biInter_mem {α : Type*} (𝔏 : Sublattice (Set ℕ)) {S : Finset α}
    (hS : S.Nonempty) {g : α → Set ℕ} (hg : ∀ a ∈ S, g a ∈ 𝔏) :
    (⋃ a ∈ S, g a) ∈ 𝔏 ∧ (⋂ a ∈ S, g a) ∈ 𝔏 := by
  classical
  induction S using Finset.induction with
  | empty => exact absurd hS Finset.not_nonempty_empty
  | @insert a S _ ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp [hg a (Finset.mem_insert_self a ∅)]
    · have hih := ih hne fun b hb ↦ hg b (Finset.mem_insert_of_mem hb)
      have hu : (⋃ b ∈ insert a S, g b) = g a ∪ ⋃ b ∈ S, g b := by ext; simp
      have hi : (⋂ b ∈ insert a S, g b) = g a ∩ ⋂ b ∈ S, g b := by ext; simp
      exact ⟨hu ▸ 𝔏.sup_mem (hg a (Finset.mem_insert_self a S)) hih.1,
        hi ▸ 𝔏.inf_mem (hg a (Finset.mem_insert_self a S)) hih.2⟩

/-- Positive disjunctive normal form characterization of `decrementSublatticeClosure L`. -/
theorem mem_decrementSublatticeClosure_iff_dnf {L X : Set ℕ} :
    X ∈ decrementSublatticeClosure L ↔ ∃ F : Finset (Finset ℕ), F.Nonempty ∧
      (∀ Γ ∈ F, Γ.Nonempty) ∧ X = ⋃ Γ ∈ F, ⋂ n ∈ Γ, (fun y : ℕ ↦ y + n) ⁻¹' L := by
  classical
  constructor
  · exact fun hX ↦ decrementSublatticeClosure_le (𝔏 := dnfUnboundedSublattice L)
      ⟨{ {0} }, Finset.singleton_nonempty _, fun Γ hΓ ↦
        Finset.mem_singleton.mp hΓ ▸ Finset.singleton_nonempty 0, by simp⟩
      (isClosedPreimage_iff.mpr fun _ ⟨F, hFne, hF, hY⟩ ↦ hY ▸ by
        refine ⟨F.image (Finset.image (· + 1)), hFne.image _, fun _ hΓ' ↦
          let ⟨Γ, hΓ, h⟩ := Finset.mem_image.mp hΓ'; h ▸ (hF Γ hΓ).image _, Set.ext fun _ ↦ ?_⟩
        simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_iInter, Finset.mem_image]
        exact ⟨fun ⟨Γ, hΓ, h⟩ ↦ ⟨Γ.image (· + 1), ⟨Γ, hΓ, rfl⟩, fun _ hn' ↦ by
            rcases Finset.mem_image.mp hn' with ⟨n, hn, rfl⟩
            simpa [Nat.add_assoc, Nat.add_comm 1 n] using h n hn⟩,
          fun ⟨_, ⟨Γ, hΓ, rfl⟩, h⟩ ↦ ⟨Γ, hΓ, fun n hn ↦ by
            simpa [Nat.add_assoc, Nat.add_comm 1 n] using
              h (n + 1) (Finset.mem_image_of_mem _ hn)⟩⟩) hX
  · rintro ⟨F, hFne, hF, rfl⟩
    have hshift : ∀ n, (fun y : ℕ ↦ y + n) ⁻¹' L ∈ decrementSublatticeClosure L :=
      Nat.rec (by simpa using self_mem_decrementSublatticeClosure L) fun n ih ↦
        (show (fun y : ℕ ↦ y + (n + 1)) ⁻¹' L = (fun y : ℕ ↦ y + 1) ⁻¹'
          ((fun y : ℕ ↦ y + n) ⁻¹' L) by ext; simp [Nat.add_assoc, Nat.add_comm 1 n]) ▸
          preimage_succ_mem_decrementSublatticeClosure ih
    exact (finset_biUnion_biInter_mem (decrementSublatticeClosure L) hFne fun Γ hΓ ↦
      (finset_biUnion_biInter_mem _ (hF Γ hΓ) fun n _ ↦ hshift n).2).1

private theorem preimage_mem_decrementSublatticeClosure_of_overlinear_dvd {f : ℕ → ℕ}
    (hfmono : Monotone f) (hdvd : ∀ a b : ℕ, ((a : ℤ) - b) ∣ ((f a : ℤ) - f b))
    (hover : ∀ a : ℕ, a ≤ f a) {L : Set ℕ} (hrec : IsRecognizable addLanguage L) :
    f ⁻¹' L ∈ decrementSublatticeClosure L := by
  classical
  obtain ⟨a, k, F, R, hF, hR, hL⟩ :=
    (isRecognizable_addLanguage_nat_iff_isEventuallyPeriodicNat L).mp hrec
  have hshift_eq : ∀ n,
      (fun y : ℕ ↦ y + n) ⁻¹' L = (fun y : ℕ ↦ y + fryingPanClamp a k n) ⁻¹' L := fun n ↦
    Set.ext fun y ↦ (fryingPanRel_iff.mp (fryingPanRel_fryingPanClamp a k n)).elim
      (fun h ↦ h ▸ Iff.rfl) fun ⟨han, hac, hmod⟩ ↦ mem_iff_of_ep_modEq hF hR hL
        (le_trans han (Nat.le_add_left _ _))
        (le_trans hac (Nat.le_add_left _ _)) (hmod.add_left y)
  rw [mem_decrementSublatticeClosure_iff_dnf]; by_cases hne : (f ⁻¹' L).Nonempty
  · have hsp := (isUnaryStablePreorderPreserving_addLanguage_nat_iff f).mpr
      ⟨hfmono, (isUnaryCongPreserving_addLanguage_nat_iff f).mpr ⟨hdvd, Or.inr hover⟩⟩
    have hpre_eq := preimage_eq_biUnion_biInter_of_preserves_syntacticPreorder
      (isUnaryStablePreorderPreserving_iff.mp hsp (isStablePreorder_syntacticPreorder _ L))
    let Γf : ℕ → Finset ℕ := fun x ↦
      (Finset.range (a + k)).filter fun m ↦ ∃ n, x + n ∈ L ∧ fryingPanClamp a k n = m
    let Fsets := (Finset.range (a + k)).powerset.filter fun Γ ↦ ∃ x ∈ f ⁻¹' L, Γf x = Γ
    have mem_F : ∀ x ∈ f ⁻¹' L, Γf x ∈ Fsets := fun x hx ↦
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), x, hx, rfl⟩
    have mem_G : ∀ x n, x + n ∈ L → fryingPanClamp a k n ∈ Γf x := fun x n hxn ↦
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (fryingPanClamp_lt a k n), n, hxn, rfl⟩
    obtain ⟨x₀, hx₀⟩ := hne
    refine ⟨Fsets, ⟨Γf x₀, mem_F x₀ hx₀⟩, fun Γ hΓ ↦ ?_, Set.ext fun y ↦ ?_⟩
    · obtain ⟨x, hx, rfl⟩ := (Finset.mem_filter.mp hΓ).2
      exact ⟨_, mem_G x (f x - x) (by simpa [Nat.add_sub_of_le (hover x)] using hx)⟩
    · simp only [Set.mem_iUnion, Set.mem_iInter, Set.mem_preimage]
      refine ⟨fun hy ↦ ⟨Γf y, mem_F y hy, fun m hm ↦ ?_⟩, fun ⟨_, hΓ, hyΓ⟩ ↦ ?_⟩
      · obtain ⟨n, hnL, rfl⟩ := (Finset.mem_filter.mp hm).2; exact (hshift_eq n).subset hnL
      · obtain ⟨x, hx, rfl⟩ := (Finset.mem_filter.mp hΓ).2; change y ∈ f ⁻¹' L; rw [hpre_eq]
        refine Set.mem_iUnion₂.mpr ⟨x, hx, Set.mem_iInter₂.mpr fun γ hγ ↦ ?_⟩
        rw [algFreezeClosure_addLanguage_nat] at hγ; obtain ⟨⟨n, rfl⟩, hn⟩ := hγ
        exact (hshift_eq n).symm.subset (hyΓ _ (mem_G x n hn))
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    obtain ⟨r₀, har₀, _, hr₀L⟩ : ∃ r₀, a ≤ r₀ ∧ r₀ < a + k ∧ r₀ ∉ L := by
      by_contra hall; push Not at hall
      have hmod := Nat.ModEq.add_left a (Nat.mod_modEq (f a - a) k)
      rw [Nat.add_sub_of_le (hover a)] at hmod
      exact (Set.ext_iff.mp hne a).mp ((mem_iff_of_ep_modEq hF hR hL (Nat.le_add_right _ _)
        (hover a) hmod).mp (hall _ (Nat.le_add_right _ _)
          (Nat.add_lt_add_left (Nat.mod_lt _ k.pos) a)))
    refine ⟨{(Finset.range k).image (a + ·)}, Finset.singleton_nonempty _,
      fun _ hΓ ↦ Finset.mem_singleton.mp hΓ ▸
        ⟨a, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr k.pos, rfl⟩⟩, ?_⟩
    rw [hne]; ext y; simp only [Set.mem_empty_iff_false, Set.mem_iUnion, Finset.mem_singleton,
      exists_prop, exists_eq_left, Set.mem_iInter, Set.mem_preimage, false_iff, not_forall]
    let j := (r₀ + k - (y + a) % k) % k
    refine ⟨a + j, Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.mod_lt _ k.pos), rfl⟩,
      fun hy ↦ ?_⟩
    have hlt_ya := Nat.mod_lt (y + a) k.pos
    have h1 := (Nat.mod_modEq (y + a) k).symm.add (Nat.mod_modEq (r₀ + k - (y + a) % k) k)
    have hsum : (y + a) % k + (r₀ + k - (y + a) % k) = r₀ + k := by omega
    rw [hsum] at h1; exact hr₀L ((mem_iff_of_ep_modEq hF hR hL (by omega) har₀
      ((Nat.add_assoc y a j ▸ h1).trans (by simp [Nat.ModEq]))).mp hy)

/-- Theorems `\label{thm origin}` and `\label{thm:ipl1}` on unbounded `Sublattice (Set ℕ)`. -/
theorem thm_origin_tfae {f : ℕ → ℕ} (hfmono : Monotone f) : List.TFAE
      [(∀ a b : ℕ, ((a : ℤ) - b) ∣ ((f a : ℤ) - f b)) ∧ (∀ a : ℕ, a ≤ f a),
       ∀ (𝔏 : Sublattice (Set ℕ)), (∀ X ∈ 𝔏, IsRegularNat X) →
         IsClosedPreimage (fun x : ℕ ↦ x + 1) (𝔏 : Set (Set ℕ)) →
         IsClosedPreimage f (𝔏 : Set (Set ℕ)),
       ∀ L : Set ℕ, IsRecognizable addLanguage L →
         IsClosedPreimage f (decrementSublatticeClosure L : Set (Set ℕ))] := by
  tfae_have 1 → 2 := fun ⟨hd, ho⟩ 𝔏 hreg hsucc ↦ isClosedPreimage_iff.mpr fun X hX ↦
    decrementSublatticeClosure_le hX hsucc
      (preimage_mem_decrementSublatticeClosure_of_overlinear_dvd hfmono hd ho
        ((isRegularNat_iff_isRecognizable X).mp (hreg X hX)))
  tfae_have 2 → 3 := fun h L hrec ↦ h _ (fun _ hX ↦ isRegularNat_of_mem_decrementSublatticeClosure
      ((isRegularNat_iff_isRecognizable L).mpr hrec) hX)
    (isClosedPreimage_iff.mpr fun _ ↦ preimage_succ_mem_decrementSublatticeClosure)
  tfae_have 3 → 1 := fun h ↦ by
    have hmem : ∀ L, IsRecognizable addLanguage L → f ⁻¹' L ∈ decrementSublatticeClosure L :=
      fun L hr ↦ isClosedPreimage_iff.mp (h L hr) (self_mem_decrementSublatticeClosure L)
    refine ⟨dvd_of_forall_finite_preimageLattice fun L hL ↦
      decrementSublatticeClosure_subset_preimageLattice L
        (hmem L (isRecognizable_addLanguage_nat_of_finite hL)), fun x ↦ ?_⟩
    obtain ⟨F, _, hF, heq⟩ := mem_decrementSublatticeClosure_iff_dnf.mp
      (hmem {f x} (isRecognizable_addLanguage_nat_of_finite (Set.finite_singleton _)))
    have hmem' : x ∈ ⋃ Γ ∈ F, ⋂ n ∈ Γ, (fun y : ℕ ↦ y + n) ⁻¹' {f x} := heq ▸ rfl
    obtain ⟨Γ, hΓF, hΓ⟩ := Set.mem_iUnion₂.mp hmem'
    obtain ⟨n, hn⟩ := hF Γ hΓF; have hfx : x + n = f x := Set.mem_iInter₂.mp hΓ n hn; omega
  tfae_finish

private theorem thm_ipl1_aux {L : Language} [L.Structure ℕ] {f : ℕ → ℕ} (hfmono : Monotone f)
    (hcp : IsUnaryCongPreserving L f ↔ IsUnaryCongPreserving addLanguage f)
    (hrec : ∀ S : Set ℕ, IsRecognizable L S ↔ IsRecognizable addLanguage S) :
    (IsUnaryCongPreserving L f ∧ ∀ a : ℕ, a ≤ f a) ↔ (∀ S : Set ℕ, IsRecognizable L S →
      IsClosedPreimage f (decrementSublatticeClosure S : Set (Set ℕ))) := by
  rw [hcp]; simp only [hrec]; have h := (thm_origin_tfae hfmono).out 1 3
  exact ⟨fun ⟨hc, ho⟩ ↦ h.mp ⟨((isUnaryCongPreserving_addLanguage_nat_iff f).mp hc).1, ho⟩,
    fun hcl ↦ let ⟨hd, ho⟩ := h.mpr hcl
      ⟨(isUnaryCongPreserving_addLanguage_nat_iff f).mpr ⟨hd, Or.inr ho⟩, ho⟩⟩

/-- Theorem `\label{thm:ipl1}` for `⟨ℕ; +⟩` (`addLanguage`). -/
theorem thm_ipl1_addLanguage {f : ℕ → ℕ} (hfmono : Monotone f) :
    (IsUnaryCongPreserving addLanguage f ∧ ∀ a : ℕ, a ≤ f a) ↔
      (∀ L : Set ℕ, IsRecognizable addLanguage L →
        IsClosedPreimage f (decrementSublatticeClosure L : Set (Set ℕ))) :=
  thm_ipl1_aux hfmono Iff.rfl fun _ ↦ Iff.rfl

/-- Membership form of `\label{thm:ipl1}` for `⟨ℕ; +⟩` (`addLanguage`). -/
theorem thm_ipl1_addLanguage_mem_iff {f : ℕ → ℕ} (hfmono : Monotone f) :
    (IsUnaryCongPreserving addLanguage f ∧ ∀ a : ℕ, a ≤ f a) ↔
      (∀ L : Set ℕ, IsRecognizable addLanguage L → f ⁻¹' L ∈ decrementSublatticeClosure L) :=
  (thm_ipl1_addLanguage hfmono).trans
    ⟨fun h L hr ↦ isClosedPreimage_iff.mp (h L hr) (self_mem_decrementSublatticeClosure L),
      fun h L hr ↦ isClosedPreimage_iff.mpr fun X hX ↦ decrementSublatticeClosure_le hX
        (isClosedPreimage_iff.mpr fun _ ↦ preimage_succ_mem_decrementSublatticeClosure)
        (h X (hr.of_mem_preimageLattice
          (decrementSublatticeClosure_subset_preimageLattice L hX)))⟩

/-- Theorem `\label{thm:ipl1}` for `⟨ℕ; Suc⟩` (`succLanguage`). -/
theorem thm_ipl1_succLanguage {f : ℕ → ℕ} (hfmono : Monotone f) :
    (IsUnaryCongPreserving succLanguage f ∧ ∀ a : ℕ, a ≤ f a) ↔
      (∀ L : Set ℕ, IsRecognizable succLanguage L →
        IsClosedPreimage f (decrementSublatticeClosure L : Set (Set ℕ))) :=
  thm_ipl1_aux hfmono (isUnaryCongPreserving_addLanguage_nat_iff_succ f).symm
    fun S ↦ (isRecognizable_addLanguage_nat_iff_succ S).symm

/-- Theorem `\label{thm:ipl1}` for `⟨ℕ; +, ×⟩` (`addMulLanguage`). -/
theorem thm_ipl1_addMulLanguage {f : ℕ → ℕ} (hfmono : Monotone f) :
    (IsUnaryCongPreserving addMulLanguage f ∧ ∀ a : ℕ, a ≤ f a) ↔
      (∀ L : Set ℕ, IsRecognizable addMulLanguage L →
        IsClosedPreimage f (decrementSublatticeClosure L : Set (Set ℕ))) :=
  thm_ipl1_aux hfmono (isUnaryCongPreserving_addMulLanguage_nat_iff f)
    isRecognizable_addMulLanguage_nat_iff

end Papers.arxiv_2608_22424
