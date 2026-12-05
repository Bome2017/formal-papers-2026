module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guoqing Wang, "Disproving Conjectures on the Davenport and Narkiewicz Constants",
arXiv:2609.29878v5, https://arxiv.org/abs/2609.29878v5.
Original paper copyright (c) 2026 Guoqing Wang, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2609_29878.RankEightFamily

import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# General Lifting Construction, Seed Corollary, and Baayen Example (`arXiv:2609.29878`, Section 3.2)

Formalizes the lattice-quotient lifting theorem (`\label{thm:lifting}`), the arbitrary-seed
unboundedness corollary (`\label{cor:any-seed}`), and the concrete application to Baayen's group
$C_2^4 \oplus C_6$ (`\label{rem:seed}`) from Section 3.2 of Guoqing Wang,
*Disproving Conjectures on the Davenport and Narkiewicz Constants* (`arXiv:2609.29878`).

## Main declarations

- `Papers.«arxiv-2609.29878».LiftedGroup`,
  `Papers.«arxiv-2609.29878».invariantFactors_liftedGroup`,
  `Papers.«arxiv-2609.29878».rank_liftedGroup`,
  `Papers.«arxiv-2609.29878».invariantFactorDavenportBound_liftedGroup`,
  `Papers.«arxiv-2609.29878».exists_liftedGroup_zeroSumFree`,
  `Papers.«arxiv-2609.29878».davenportExcess_liftedGroup_int`,
  `Papers.«arxiv-2609.29878».davenportExcess_liftedGroup` (`\label{thm:lifting}`).
- `Papers.«arxiv-2609.29878».exists_rank_eq_and_lt_davenportExcess_of_pos` (`\label{cor:any-seed}`).
- `Papers.«arxiv-2609.29878».invariantFactorDavenportBound_zmod_two_pow_four_prod_six`,
  `Papers.«arxiv-2609.29878».exists_isZeroSumFree_zmod_two_pow_four_prod_six`,
  `Papers.«arxiv-2609.29878».davenportExcess_liftedGroup_baayen`,
  `Papers.«arxiv-2609.29878».invariantFactors_liftedGroup_baayen` (`\label{rem:seed}`).

## Source correspondence

`arXiv:2609.29878`
(`Disproving_Conjectures_on_the_Davenport_and_Narkiewicz_Constants-for_Arxiv-11-2.tex`):
- `\label{thm:lifting}` (`lines 582–758`): `LiftedGroup`, `invariantFactors_liftedGroup`,
  `rank_liftedGroup`, `invariantFactorDavenportBound_liftedGroup`,
  `exists_liftedGroup_zeroSumFree`, `davenportExcess_liftedGroup_int`,
  `davenportExcess_liftedGroup`.
- `\label{cor:any-seed}` (`lines 762–781`): `exists_rank_eq_and_lt_davenportExcess_of_pos`.
- `\label{rem:seed}` (`lines 785–794`):
  `invariantFactorDavenportBound_zmod_two_pow_four_prod_six`,
  `exists_isZeroSumFree_zmod_two_pow_four_prod_six`, `davenportExcess_liftedGroup_baayen`,
  `invariantFactors_liftedGroup_baayen`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_29878

open AddCommGroup AddCommMonoid
open scoped Pointwise

/-! ### 1. General lifting construction (`\label{thm:lifting}`) -/

/-- For a finite abelian group $A$ with invariant factors $n_1, \dots, n_r$ and integers $m, k$,
`LiftedGroup A m k` is the group
$A_{m,k} = (\mathbb{Z}/m\mathbb{Z})^{k-r} \times \prod_{i=1}^r \mathbb{Z}/(m n_i)\mathbb{Z}$
(`\label{thm:lifting}`). -/
def LiftedGroup (A : Type*) [AddCommGroup A] [Finite A] (m k : ℕ) : Type :=
  (Fin (k - (invariantFactors A).length) → ZMod m) ×
    ∀ i : Fin (invariantFactors A).length, ZMod (m * (invariantFactors A)[i])

private lemma neZero_invariantFactor (A : Type*) [AddCommGroup A] [Finite A]
    (i : Fin (invariantFactors A).length) :
    NeZero (invariantFactors A)[i] :=
  ⟨Nat.ne_of_gt (lt_trans Nat.zero_lt_one
    ((isInvariantFactorChain_invariantFactors A).one_lt (List.getElem_mem i.2)))⟩

/-- Canonical `AddCommGroup` instance on `LiftedGroup A m k`. -/
noncomputable instance instAddCommGroupLiftedGroup (A : Type*) [AddCommGroup A] [Finite A]
    (m k : ℕ) :
    AddCommGroup (LiftedGroup A m k) :=
  inferInstanceAs <| AddCommGroup
    ((Fin (k - (invariantFactors A).length) → ZMod m) ×
      ∀ i : Fin (invariantFactors A).length, ZMod (m * (invariantFactors A)[i]))

/-- Canonical `Finite` instance on `LiftedGroup A m k` when `[NeZero m]`. -/
instance instFiniteLiftedGroup (A : Type*) [AddCommGroup A] [Finite A] (m k : ℕ) [NeZero m] :
    Finite (LiftedGroup A m k) := by
  let _inst := neZero_invariantFactor A
  exact inferInstanceAs <| Finite
    ((Fin (k - (invariantFactors A).length) → ZMod m) ×
      ∀ i : Fin (invariantFactors A).length, ZMod (m * (invariantFactors A)[i]))

/-- Canonical `DecidableEq` instance on `LiftedGroup A m k`. -/
noncomputable instance instDecidableEqLiftedGroup (A : Type*) [AddCommGroup A] [Finite A]
    (m k : ℕ) :
    DecidableEq (LiftedGroup A m k) :=
  inferInstanceAs <| DecidableEq
    ((Fin (k - (invariantFactors A).length) → ZMod m) ×
      ∀ i : Fin (invariantFactors A).length, ZMod (m * (invariantFactors A)[i]))

/-- Canonical `Nontrivial` instance on `LiftedGroup A m k` when `[Nontrivial A]` and
`[NeZero m]`. -/
instance instNontrivialLiftedGroup (A : Type*) [AddCommGroup A] [Finite A] [Nontrivial A]
    (m k : ℕ) [NeZero m] :
    Nontrivial (LiftedGroup A m k) := by
  have hr : 0 < (invariantFactors A).length := by
    rw [← rank_eq_length_invariantFactors]
    exact AddGroup.rank_pos A
  let i₀ : Fin (invariantFactors A).length := ⟨0, hr⟩
  have hgt : 1 < (invariantFactors A)[i₀] :=
    (isInvariantFactorChain_invariantFactors A).one_lt (List.getElem_mem i₀.2)
  have hm_pos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hprod_gt : 1 < m * (invariantFactors A)[i₀] := by nlinarith
  let x : LiftedGroup A m k := ((0 : Fin (k - (invariantFactors A).length) → ZMod m), 0)
  let y : LiftedGroup A m k :=
    ((0 : Fin (k - (invariantFactors A).length) → ZMod m), fun i ↦ if i = i₀ then 1 else 0)
  refine ⟨⟨x, y, fun heq ↦ ?_⟩⟩
  have h01 : ((1 : ℕ) : ZMod (m * (invariantFactors A)[i₀])) = 0 := by
    simpa [x, y] using (congrFun (congrArg Prod.snd heq) i₀).symm
  have hdvd : m * (invariantFactors A)[i₀] ∣ 1 := (ZMod.natCast_eq_zero_iff 1 _).mp h01
  exact absurd (Nat.le_of_dvd Nat.one_pos hdvd) (by omega)

private noncomputable def liftedGroupAddEquiv (A : Type*) [AddCommGroup A] [Finite A] (m k : ℕ) :
    LiftedGroup A m k ≃+
      ((Fin (k - (invariantFactors A).length) → ZMod m) ×
        ∀ i : Fin (invariantFactors A).length, ZMod (m * (invariantFactors A)[i])) :=
  AddEquiv.refl _

private def piMapMulEquiv (l : List ℕ) (m : ℕ) :
    (∀ i : Fin l.length, ZMod (m * l[i])) ≃+
      ∀ i : Fin (l.map (m * ·)).length, ZMod (l.map (m * ·))[i] :=
  { toFun := fun f i ↦ ZMod.ringEquivCongr (by simp) (f (Fin.cast (by simp) i))
    invFun := fun g i ↦ ZMod.ringEquivCongr (by simp) (g (Fin.cast (by simp) i))
    left_inv := fun f ↦ funext fun i ↦ ringEquivCongr_trans_self (by simp) (by simp) (f i)
    right_inv := fun g ↦ funext fun i ↦ ringEquivCongr_trans_self (by simp) (by simp) (g i)
    map_add' := fun _ _ ↦ funext fun _ ↦ by simp }

/-- Canonical invariant factors of `LiftedGroup A m k` for $m \ge 2$. -/
theorem invariantFactors_liftedGroup (A : Type*) [AddCommGroup A] [Finite A] {m k : ℕ}
    [NeZero m] (hm : 2 ≤ m) :
    invariantFactors (LiftedGroup A m k) =
      List.replicate (k - (invariantFactors A).length) m ++
        (invariantFactors A).map (m * ·) := by
  have hd := isInvariantFactorChain_invariantFactors A
  have hmap_chain : IsInvariantFactorChain ((invariantFactors A).map (m * ·)) :=
    isInvariantFactorChain_map_mul hd fun x hx ↦ by
      have hx1 : 1 < x := hd.one_lt hx
      nlinarith
  have hchain : IsInvariantFactorChain
      (List.replicate (k - (invariantFactors A).length) m ++ (invariantFactors A).map (m * ·)) := by
    refine isInvariantFactorChain_replicate_append (by omega : 1 < m) hmap_chain ?_ _
    intro y hy
    rcases List.mem_map.mp hy with ⟨x, _, rfl⟩
    exact ⟨x, rfl⟩
  let e : LiftedGroup A m k ≃+
      ∀ i : Fin (List.replicate (k - (invariantFactors A).length) m ++
        (invariantFactors A).map (m * ·)).length,
        ZMod (List.replicate (k - (invariantFactors A).length) m ++
          (invariantFactors A).map (m * ·))[i] :=
    (liftedGroupAddEquiv A m k).trans
      (((piReplicateZModEquiv (k := k - (invariantFactors A).length) (m := m)).prodCongr
        (piMapMulEquiv (invariantFactors A) m)).trans piAppendAddEquiv)
  exact invariantFactors_of_list_equiv hchain e

/-- For $m \ge 2$ and $k \ge r(A)$, `AddGroup.rank (LiftedGroup A m k) = k`. -/
theorem rank_liftedGroup (A : Type*) [AddCommGroup A] [Finite A] {m k : ℕ} [NeZero m]
    (hm : 2 ≤ m) (hk : AddGroup.rank A ≤ k) :
    AddGroup.rank (LiftedGroup A m k) = k := by
  rw [rank_eq_length_invariantFactors] at hk ⊢
  rw [invariantFactors_liftedGroup A hm]
  simp
  omega

/-- Exact invariant-factor Davenport bound of `LiftedGroup A m k` for $m \ge 2$ and $k \ge r(A)$:
$D^*(A_{m,k}) = m (D^*(A) - 1 + k) - k + 1$. -/
theorem invariantFactorDavenportBound_liftedGroup (A : Type*) [AddCommGroup A] [Finite A]
    {m k : ℕ} [NeZero m] (hm : 2 ≤ m) (hk : AddGroup.rank A ≤ k) :
    invariantFactorDavenportBound (LiftedGroup A m k) =
      m * (invariantFactorDavenportBound A - 1 + k) - k + 1 := by
  have hd := isInvariantFactorChain_invariantFactors A
  rw [rank_eq_length_invariantFactors] at hk
  rw [invariantFactorDavenportBound_def, invariantFactors_liftedGroup A hm,
    invariantFactorDavenportBound_def, List.map_append, List.sum_append, List.map_replicate,
    List.sum_replicate, smul_eq_mul, list_sum_map_sub_one_eq_fin_sum,
    list_sum_map_sub_one_eq_fin_sum]
  set r := (invariantFactors A).length
  have hsum_map :
      ∑ i : Fin ((invariantFactors A).map (m * ·)).length,
        (((invariantFactors A).map (m * ·))[i] - 1) + r =
      m * (∑ i : Fin r, ((invariantFactors A)[i] - 1) + r) := by
    have hlen : ((invariantFactors A).map (m * ·)).length = r := by simp [r]
    calc ∑ i : Fin ((invariantFactors A).map (m * ·)).length,
          (((invariantFactors A).map (m * ·))[i] - 1) + r
        = ∑ i : Fin r, (m * (invariantFactors A)[i] - 1) + ∑ _ : Fin r, 1 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
            congr 1
            rw [← Fin.sum_congr' _ hlen]
            exact Finset.sum_congr rfl fun i _ ↦ by simp
      _ = ∑ i : Fin r, (m * (invariantFactors A)[i] - 1 + 1) := Finset.sum_add_distrib.symm
      _ = ∑ i : Fin r, m * (invariantFactors A)[i] := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hpos : 1 ≤ (invariantFactors A)[i] := hd.pos (List.getElem_mem i.2)
            have hmpos : 1 ≤ m * (invariantFactors A)[i] := Nat.mul_pos (by omega) hpos
            omega
      _ = m * ∑ i : Fin r, (invariantFactors A)[i] := (Finset.mul_sum _ _ _).symm
      _ = m * (∑ i : Fin r, ((invariantFactors A)[i] - 1) + r) := by
            congr 1
            symm
            calc ∑ i : Fin r, ((invariantFactors A)[i] - 1) + r
                = ∑ i : Fin r, ((invariantFactors A)[i] - 1 + 1) := by
                    rw [Finset.sum_add_distrib]; simp
              _ = ∑ i : Fin r, (invariantFactors A)[i] := by
                    refine Finset.sum_congr rfl fun i _ ↦ ?_
                    have hpos : 1 ≤ (invariantFactors A)[i] := hd.pos (List.getElem_mem i.2)
                    omega
  set dStar := ∑ i : Fin r, ((invariantFactors A)[i] - 1)
  have h1 : 1 + dStar - 1 = dStar := by omega
  rw [h1]
  change 1 + ((k - r) * (m - 1) + ∑ i : Fin ((invariantFactors A).map (m * ·)).length,
    (((invariantFactors A).map (m * ·))[i] - 1)) = m * (dStar + k) - k + 1
  have h2 : (k - r) * (m - 1) + m * (dStar + r) - r = m * (dStar + k) - k := by
    have hk_le : k ≤ m * (dStar + k) := by
      calc k ≤ 1 * (dStar + k) := by omega
        _ ≤ m * (dStar + k) := Nat.mul_le_mul_right _ (by omega)
    have hr_le : r ≤ (k - r) * (m - 1) + m * (dStar + r) := by
      have : r ≤ m * (dStar + r) := by
        calc r ≤ 1 * (dStar + r) := by omega
          _ ≤ m * (dStar + r) := Nat.mul_le_mul_right _ (by omega)
      omega
    zify [hk, show 1 ≤ m by omega, hk_le, hr_le]
    ring
  omega

private def piConsZModEquiv (a : ℕ) (l : List ℕ) :
    (∀ i : Fin (a :: l).length, ZMod (a :: l)[i]) ≃+ ZMod a × ∀ i : Fin l.length, ZMod l[i] where
  toFun f := (f ⟨0, by simp⟩, fun i ↦ f i.succ)
  invFun p := Fin.cases p.1 p.2
  left_inv f := funext (Fin.cases rfl (fun _ ↦ rfl))
  right_inv _ := Prod.ext rfl rfl
  map_add' _ _ := rfl

private lemma exists_scaled_gcd_sweep (m a : ℕ) (l : List ℕ) (hm : 0 < m) (ha : 0 < a)
    (hl : ∀ x ∈ l, 0 < x) :
    ∃ (c : ℕ) (l' : List ℕ),
      l'.length = l.length ∧ 0 < c ∧ (∀ y ∈ l', 0 < y) ∧ c ∣ a ∧ (∀ y ∈ l', c ∣ y) ∧
      (∀ k : ℕ, k ∣ a → (∀ x ∈ l, k ∣ x) → k ∣ c ∧ ∀ y ∈ l', k ∣ y) ∧
      Nonempty ((ZMod a × ∀ i : Fin l.length, ZMod l[i]) ≃+
        (ZMod c × ∀ i : Fin l'.length, ZMod l'[i])) ∧
      Nonempty ((ZMod (m * a) × ∀ i : Fin l.length, ZMod (m * l[i])) ≃+
        (ZMod (m * c) × ∀ i : Fin l'.length, ZMod (m * l'[i]))) := by
  induction l generalizing a with
  | nil =>
    exact ⟨a, [], rfl, ha, by simp, dvd_rfl, by simp, fun _ h _ ↦ ⟨h, by simp⟩,
      ⟨.refl _⟩, ⟨.refl _⟩⟩
  | cons b rest ih =>
    rcases List.forall_mem_cons.mp hl with ⟨hb, hrest⟩
    obtain ⟨c, rest', hlen, hc_pos, hrest'_pos, hc_dvd_g, hc_dvd_rest', hk_prop,
      ⟨e_rest⟩, ⟨em_rest⟩⟩ := ih (Nat.gcd a b) (Nat.gcd_pos_of_pos_left b ha) hrest
    refine ⟨c, Nat.lcm a b :: rest', by simp [hlen], hc_pos,
      List.forall_mem_cons.mpr ⟨Nat.lcm_pos ha hb, hrest'_pos⟩,
      dvd_trans hc_dvd_g (Nat.gcd_dvd_left a b), List.forall_mem_cons.mpr
        ⟨dvd_trans hc_dvd_g (dvd_trans (Nat.gcd_dvd_right a b) (Nat.dvd_lcm_right a b)),
         hc_dvd_rest'⟩, fun k hka hk_all ↦ ?_, ⟨?_⟩, ⟨?_⟩⟩
    · rcases List.forall_mem_cons.mp hk_all with ⟨hkb, hk_rest⟩
      obtain ⟨hkc, hk_rest'⟩ := hk_prop k (Nat.dvd_gcd hka hkb) hk_rest
      exact ⟨hkc, List.forall_mem_cons.mpr ⟨dvd_trans hka (Nat.dvd_lcm_left a b), hk_rest'⟩⟩
    · exact ((AddEquiv.refl (ZMod a)).prodCongr (piConsZModEquiv b rest)).trans <|
        AddEquiv.prodAssoc.symm.trans <|
        ((ZMod.prodGcdLcmAddEquiv a b).prodCongr (.refl _)).trans <|
        AddEquiv.prodAssoc.trans <| ((AddEquiv.refl _).prodCongr AddEquiv.prodComm).trans <|
        AddEquiv.prodAssoc.symm.trans <| (e_rest.prodCongr (.refl _)).trans <|
        AddEquiv.prodAssoc.trans <| ((AddEquiv.refl _).prodCongr AddEquiv.prodComm).trans <|
        (AddEquiv.refl _).prodCongr (piConsZModEquiv (Nat.lcm a b) rest').symm
    · have hgcd_m : Nat.gcd (m * a) (m * b) = m * Nat.gcd a b := Nat.gcd_mul_left m a b
      have hlcm_m : Nat.lcm (m * a) (m * b) = m * Nat.lcm a b := by
        apply Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_left (m * b) (Nat.mul_pos hm ha))
        rw [Nat.gcd_mul_lcm, hgcd_m]
        calc (m * a) * (m * b)
            = m * (m * (a * b)) := by ring
          _ = m * (m * (Nat.gcd a b * Nat.lcm a b)) := by rw [Nat.gcd_mul_lcm]
          _ = m * Nat.gcd a b * (m * Nat.lcm a b) := by ring
      let step_m : ZMod (m * a) × ZMod (m * b) ≃+
          ZMod (m * Nat.gcd a b) × ZMod (m * Nat.lcm a b) :=
        (ZMod.prodGcdLcmAddEquiv (m * a) (m * b)).trans
          ((ZMod.ringEquivCongr hgcd_m).toAddEquiv.prodCongr
            (ZMod.ringEquivCongr hlcm_m).toAddEquiv)
      let cons_in : (∀ i : Fin (b :: rest).length, ZMod (m * (b :: rest)[i])) ≃+
          ZMod (m * b) × ∀ i : Fin rest.length, ZMod (m * rest[i]) :=
        (piMapMulEquiv (b :: rest) m).trans
          ((piConsZModEquiv (m * b) (rest.map (m * ·))).trans
            ((AddEquiv.refl _).prodCongr (piMapMulEquiv rest m).symm))
      let cons_out : (∀ i : Fin (Nat.lcm a b :: rest').length,
          ZMod (m * (Nat.lcm a b :: rest')[i])) ≃+
          ZMod (m * Nat.lcm a b) × ∀ i : Fin rest'.length, ZMod (m * rest'[i]) :=
        (piMapMulEquiv (Nat.lcm a b :: rest') m).trans
          ((piConsZModEquiv (m * Nat.lcm a b) (rest'.map (m * ·))).trans
            ((AddEquiv.refl _).prodCongr (piMapMulEquiv rest' m).symm))
      exact ((AddEquiv.refl (ZMod (m * a))).prodCongr cons_in).trans <|
        AddEquiv.prodAssoc.symm.trans <|
        (step_m.prodCongr (.refl _)).trans <|
        AddEquiv.prodAssoc.trans <| ((AddEquiv.refl _).prodCongr AddEquiv.prodComm).trans <|
        AddEquiv.prodAssoc.symm.trans <| (em_rest.prodCongr (.refl _)).trans <|
        AddEquiv.prodAssoc.trans <| ((AddEquiv.refl _).prodCongr AddEquiv.prodComm).trans <|
        (AddEquiv.refl _).prodCongr cons_out.symm

private lemma exists_scaled_divisibility_chain (m n : ℕ) (hm : 0 < m) :
    ∀ (l : List ℕ), l.length = n → (∀ x ∈ l, 0 < x) →
      ∃ c : List ℕ, c.length = n ∧ (∀ x ∈ c, 0 < x) ∧ c.IsChain (· ∣ ·) ∧
        (∀ k : ℕ, (∀ x ∈ l, k ∣ x) → ∀ y ∈ c, k ∣ y) ∧
        Nonempty ((∀ i : Fin l.length, ZMod l[i]) ≃+ ∀ i : Fin c.length, ZMod c[i]) ∧
        Nonempty ((∀ i : Fin l.length, ZMod (m * l[i])) ≃+
          ∀ i : Fin c.length, ZMod (m * c[i])) := by
  induction n with
  | zero =>
    rintro l hlen _; obtain rfl := List.eq_nil_of_length_eq_zero hlen
    exact ⟨[], rfl, by simp, .nil, fun _ _ ↦ by simp, ⟨.refl _⟩, ⟨.refl _⟩⟩
  | succ n ih =>
    rintro (_ | ⟨a, rest⟩) hlen hl_pos; · simp at hlen
    rcases List.forall_mem_cons.mp hl_pos with ⟨ha, hrest_pos⟩
    obtain ⟨c₁, l', hl'_len, hc₁_pos, hl'_pos, _, hc₁_dvd_l', hk_sweep, ⟨e_sweep⟩, ⟨em_sweep⟩⟩ :=
      exists_scaled_gcd_sweep m a rest hm ha hrest_pos
    obtain ⟨ctail, hctail_len, hctail_pos, hctail_chain, hk_tail, ⟨e_tail⟩, ⟨em_tail⟩⟩ :=
      ih l' (hl'_len.trans (Nat.succ.inj hlen)) hl'_pos
    have hc₁_ctail : ∀ y ∈ ctail, c₁ ∣ y := hk_tail c₁ hc₁_dvd_l'
    let cons_in : (∀ i : Fin (a :: rest).length, ZMod (m * (a :: rest)[i])) ≃+
        ZMod (m * a) × ∀ i : Fin rest.length, ZMod (m * rest[i]) :=
      (piMapMulEquiv (a :: rest) m).trans
        ((piConsZModEquiv (m * a) (rest.map (m * ·))).trans
          ((AddEquiv.refl _).prodCongr (piMapMulEquiv rest m).symm))
    let cons_out : (∀ i : Fin (c₁ :: ctail).length, ZMod (m * (c₁ :: ctail)[i])) ≃+
        ZMod (m * c₁) × ∀ i : Fin ctail.length, ZMod (m * ctail[i]) :=
      (piMapMulEquiv (c₁ :: ctail) m).trans
        ((piConsZModEquiv (m * c₁) (ctail.map (m * ·))).trans
          ((AddEquiv.refl _).prodCongr (piMapMulEquiv ctail m).symm))
    refine ⟨c₁ :: ctail, by simp [hctail_len], List.forall_mem_cons.mpr ⟨hc₁_pos, hctail_pos⟩,
      hctail_chain.cons fun y hy ↦ hc₁_ctail y (List.mem_of_mem_head? hy),
      fun k hk_all ↦ ?_,
      ⟨(piConsZModEquiv a rest).trans <| e_sweep.trans <|
        ((AddEquiv.refl _).prodCongr e_tail).trans (piConsZModEquiv c₁ ctail).symm⟩,
      ⟨cons_in.trans <| em_sweep.trans <|
        ((AddEquiv.refl _).prodCongr em_tail).trans cons_out.symm⟩⟩
    rcases List.forall_mem_cons.mp hk_all with ⟨hka, hk_rest⟩
    obtain ⟨hkc₁, hk_l'⟩ := hk_sweep k hka hk_rest
    exact List.forall_mem_cons.mpr ⟨hkc₁, hk_tail k hk_l'⟩

private lemma split_ones_chain (c : List ℕ) (hc_pos : ∀ x ∈ c, 0 < x)
    (hc_chain : c.IsChain (· ∣ ·)) :
    ∃ d : List ℕ, IsInvariantFactorChain d ∧
      c = List.replicate (c.length - d.length) 1 ++ d := by
  induction c with
  | nil => exact ⟨[], isInvariantFactorChain_nil, rfl⟩
  | cons x cs ih =>
    rcases List.forall_mem_cons.mp hc_pos with ⟨hx_pos, hcs_pos⟩
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hx_pos) with rfl | hx_gt
    · obtain ⟨d, hd, hcs_eq⟩ := ih hcs_pos hc_chain.tail
      have hd_le : d.length ≤ cs.length := by
        have := congrArg List.length hcs_eq
        simp at this
        omega
      refine ⟨d, hd, ?_⟩
      have hsub : (1 :: cs).length - d.length = (cs.length - d.length) + 1 := by simp; omega
      rw [hsub, List.replicate_succ, List.cons_append, ← hcs_eq]
    · have : IsTrans ℕ (· ∣ ·) := ⟨fun _ _ _ ↦ Nat.dvd_trans⟩
      refine ⟨x :: cs, isInvariantFactorChain_iff.mpr ⟨List.forall_mem_cons.mpr
        ⟨hx_gt, fun y hy ↦ lt_of_lt_of_le hx_gt
          (Nat.le_of_dvd (hcs_pos y hy) (hc_chain.rel_cons hy))⟩, hc_chain⟩, ?_⟩
      simp

private lemma drop_ones_addEquiv (k : ℕ) (d : List ℕ) :
    Nonempty ((∀ i : Fin (List.replicate k 1 ++ d).length,
      ZMod (List.replicate k 1 ++ d)[i]) ≃+ ∀ j : Fin d.length, ZMod d[j]) := by
  have : Subsingleton (Fin k → ZMod 1) := inferInstance
  exact ⟨piAppendAddEquiv.symm.trans
    (((piReplicateZModEquiv (k := k) (m := 1)).symm.prodCongr (.refl _)).trans
      prodSubsingletonLeftAddEquiv)⟩

/-- **General lifting theorem** (`\label{thm:lifting}`): let $A$ be a finite abelian group,
$g : \mathrm{Fin}\,k \to A$ a family generating $A$, and $t : \mathrm{Fin}\,k \to \mathbb{N}$
multiplicities such that no nonzero submultiplicity tuple $a \le t$ satisfies
$\sum_i a_i g_i = 0$ (total length $L = \sum_i t_i$). Then for every $m \ge 2$, the group
`LiftedGroup A m k` admits an injective generating family
$u : \mathrm{Fin}\,k \to \mathrm{LiftedGroup}\,A\,m\,k$ and a zero-sum-free sequence of length
$m (L + k) - k$ supported on $\mathrm{range}\,u$. -/
theorem exists_liftedGroup_zeroSumFree {A : Type*} [AddCommGroup A] [Finite A]
    {k : ℕ} {g : Fin k → A}
    (hg_gen : AddSubgroup.closure (Set.range g) = ⊤) (t : Fin k → ℕ)
    {L : ℕ} (hL : ∑ i : Fin k, t i = L)
    (hT : ∀ a : Fin k → ℕ, (∀ i, a i ≤ t i) → a ≠ 0 → ∑ i : Fin k, a i • g i ≠ 0)
    {m : ℕ} (hm : 2 ≤ m) :
    ∃ (u : Fin k → LiftedGroup A m k) (S : Fin (m * (L + k) - k) → LiftedGroup A m k),
      Function.Injective u ∧
      AddSubgroup.closure (Set.range u) = ⊤ ∧
      Set.range S = Set.range u ∧
      IsZeroSumFree S := by
  let φ : (Fin k → ℤ) →+ A :=
    { toFun := fun z ↦ ∑ i : Fin k, z i • g i
      map_zero' := by simp
      map_add' := fun x y ↦ by simp [add_smul, Finset.sum_add_distrib] }
  have hφ_surj : Function.Surjective φ := by
    intro x
    have hx : x ∈ AddSubgroup.closure (Set.range g) := by rw [hg_gen]; trivial
    refine AddSubgroup.closure_induction ?_ ⟨0, by simp [φ]⟩ ?_ ?_ hx
    · rintro _ ⟨i, rfl⟩
      refine ⟨Pi.single i 1, ?_⟩
      simp [φ, Pi.single_apply]
    · rintro a b _ _ ⟨za, rfl⟩ ⟨zb, rfl⟩
      exact ⟨za + zb, map_add φ za zb⟩
    · rintro a _ ⟨za, rfl⟩
      exact ⟨-za, map_neg φ za⟩
  let Λ : Submodule ℤ (Fin k → ℤ) := φ.ker.toIntSubmodule
  let mΛ : Submodule ℤ (Fin k → ℤ) := (m : ℤ) • Λ
  have hfin_quot_Λ : Finite ((Fin k → ℤ) ⧸ Λ) :=
    Finite.of_injective _ (QuotientAddGroup.kerLift_injective φ)
  have hrk_Λ : Module.finrank ℤ Λ = Module.finrank ℤ (Fin k → ℤ) :=
    (Submodule.finiteQuotient_iff Λ).mp hfin_quot_Λ
  have hm_ne : (m : ℤ) ≠ 0 := by omega
  let mulM : Λ ≃ₗ[ℤ] mΛ :=
    LinearEquiv.ofBijective
      ((LinearMap.lsmul ℤ (Fin k → ℤ) (m : ℤ)).comp Λ.subtype |>.codRestrict mΛ
        fun x ↦ Submodule.smul_mem_pointwise_smul x.1 (m : ℤ) Λ x.2)
      ⟨fun x y hxy ↦ Subtype.ext <|
          smul_right_injective (Fin k → ℤ) hm_ne (congrArg Subtype.val hxy),
       fun ⟨y, hy⟩ ↦ by
         obtain ⟨z, hz, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists y (m : ℤ) Λ).mp hy
         exact ⟨⟨z, hz⟩, rfl⟩⟩
  have hrk_mΛ : Module.finrank ℤ mΛ = Module.finrank ℤ (Fin k → ℤ) :=
    mulM.symm.finrank_eq.trans hrk_Λ
  let bStd : Module.Basis (Fin k) ℤ (Fin k → ℤ) := Pi.basisFun ℤ (Fin k)
  let aSNF := Submodule.smithNormalFormCoeffs bStd hrk_Λ
  let bTop := Submodule.smithNormalFormTopBasis bStd hrk_Λ
  let bBot := Submodule.smithNormalFormBotBasis bStd hrk_Λ
  have hbBot_eq : ∀ i, (bBot i : Fin k → ℤ) = aSNF i • bTop i :=
    Submodule.smithNormalFormBotBasis_def bStd hrk_Λ
  have haSNF_ne : ∀ i, aSNF i ≠ 0 := Submodule.smithNormalFormCoeffs_ne_zero bStd hrk_Λ
  have hbTop_sum : ∀ (c : Fin k → ℤ) (i : Fin k),
      bTop.repr (∑ j : Fin k, c j • bTop j) i = c i := by
    intro c i
    rw [bTop.repr_sum_self]
  have hmΛ_mem : ∀ v : Fin k → ℤ, v ∈ mΛ ↔ ∀ i : Fin k, ((m : ℤ) * aSNF i) ∣ bTop.repr v i := by
    intro v
    rw [Submodule.mem_smul_pointwise_iff_exists]
    have hΛ_mem : ∀ u : Fin k → ℤ, u ∈ Λ ↔ ∀ i : Fin k, aSNF i ∣ bTop.repr u i := by
      intro u
      rw [bBot.mem_submodule_iff']
      have hrepr : ∀ (c : Fin k → ℤ) (i : Fin k),
          bTop.repr (∑ j : Fin k, c j • (bBot j : Fin k → ℤ)) i = aSNF i * c i := by
        intro c i
        have hsum : (∑ j : Fin k, c j • (bBot j : Fin k → ℤ)) =
            ∑ j : Fin k, (c j * aSNF j) • bTop j :=
          Finset.sum_congr rfl fun j _ ↦ by rw [hbBot_eq j, ← mul_smul]
        rw [hsum, hbTop_sum, mul_comm]
      constructor
      · rintro ⟨c, rfl⟩ i; exact ⟨c i, hrepr c i⟩
      · intro hdvd; choose c hc using hdvd
        exact ⟨c, bTop.ext_elem fun i ↦ (hc i).trans (hrepr c i).symm⟩
    constructor
    · rintro ⟨u, hu, rfl⟩ i
      obtain ⟨c, hc⟩ := (hΛ_mem u).mp hu i
      exact ⟨c, by rw [map_smul, Finsupp.smul_apply, smul_eq_mul, hc, mul_assoc]⟩
    · intro hdvd
      have hdiv_m : ∀ i : Fin k, (m : ℤ) ∣ bTop.repr v i := fun i ↦
        dvd_trans (dvd_mul_right (m : ℤ) (aSNF i)) (hdvd i)
      choose q hq using hdiv_m
      let u : Fin k → ℤ := ∑ i : Fin k, q i • bTop i
      have hu_repr : ∀ i : Fin k, bTop.repr u i = q i := hbTop_sum q
      have hm_u : (m : ℤ) • u = v := bTop.ext_elem fun i ↦ by
        rw [map_smul, Finsupp.smul_apply, smul_eq_mul, hu_repr i, ← hq i]
      have hu_Λ : u ∈ Λ := (hΛ_mem u).mpr fun i ↦ by
        obtain ⟨c, hc⟩ := hdvd i
        refine ⟨c, mul_left_cancel₀ hm_ne ?_⟩
        rw [← mul_assoc, ← hc, hq i, hu_repr i]
      exact ⟨u, hu_Λ, hm_u⟩
  let N_mΛ : Submodule ℤ (Fin k → ℤ) :=
    Submodule.pi Set.univ fun i ↦ Ideal.span ({(m : ℤ) * aSNF i} : Set ℤ)
  have hmap_mΛ : Submodule.map (bTop.equivFun : (Fin k → ℤ) →ₗ[ℤ] Fin k → ℤ) mΛ = N_mΛ := by
    ext x
    simp only [N_mΛ, Submodule.mem_map, Submodule.mem_pi, Ideal.mem_span_singleton,
      Set.mem_univ, hmΛ_mem, LinearEquiv.coe_coe, Module.Basis.equivFun_apply, forall_true_left]
    constructor
    · rintro ⟨v, hv, rfl⟩ i; exact hv i
    · intro hdvd
      refine ⟨∑ i, x i • bTop i, fun i ↦ ?_, ?_⟩
      · rw [hbTop_sum]; exact hdvd i
      · ext i; exact hbTop_sum x i
  let B := (Fin k → ℤ) ⧸ mΛ
  let eB_pi : B ≃+ ∀ i : Fin k, ZMod (m * (aSNF i).natAbs) := by
    let eq1 := (Submodule.Quotient.equiv mΛ N_mΛ bTop.equivFun hmap_mΛ).toAddEquiv
    let eq2 := (Submodule.quotientPi (R := ℤ)
      (fun i : Fin k ↦ Ideal.span ({(m : ℤ) * aSNF i} : Set ℤ))).toAddEquiv
    let eq3 : (∀ i : Fin k, ℤ ⧸ Ideal.span ({(m : ℤ) * aSNF i} : Set ℤ)) ≃+
        ∀ i : Fin k, ZMod (m * (aSNF i).natAbs) :=
      AddEquiv.piCongrRight fun i ↦
        (Int.quotientSpanEquivZMod ((m : ℤ) * aSNF i)).toAddEquiv.trans
          (ZMod.ringEquivCongr (by rw [Int.natAbs_mul, Int.natAbs_natCast])).toAddEquiv
    exact (eq1.trans eq2).trans eq3
  let eΛ_pi : ((Fin k → ℤ) ⧸ Λ) ≃+ ∀ i : Fin k, ZMod (aSNF i).natAbs :=
    Submodule.quotientEquivPiZMod Λ bStd hrk_Λ
  let eA_quot : ((Fin k → ℤ) ⧸ Λ) ≃+ A :=
    QuotientAddGroup.quotientKerEquivOfSurjective φ hφ_surj
  let lSNF : List ℕ := List.ofFn fun i : Fin k ↦ (aSNF i).natAbs
  have hlSNF_len : lSNF.length = k := List.length_ofFn
  have hlSNF_get : ∀ i : Fin lSNF.length, lSNF[i] = (aSNF (Fin.cast hlSNF_len i)).natAbs :=
    fun i ↦ by simp [lSNF]; rfl
  have hlSNF_get' : ∀ i : Fin k, lSNF[Fin.cast hlSNF_len.symm i] = (aSNF i).natAbs :=
    fun i ↦ by simp [lSNF]
  have hlSNF_pos : ∀ x ∈ lSNF, 0 < x := by
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact Int.natAbs_pos.mpr (haSNF_ne i)
  obtain ⟨cList, hc_len, hc_pos, hc_chain, _, ⟨e_unscaled⟩, ⟨e_scaled⟩⟩ :=
    exists_scaled_divisibility_chain m k (by omega) lSNF hlSNF_len hlSNF_pos
  obtain ⟨dList, hd_chain, hc_split⟩ := split_ones_chain cList hc_pos hc_chain
  obtain ⟨e_drop⟩ := drop_ones_addEquiv (cList.length - dList.length) dList
  let e_lSNF_A : (∀ i : Fin lSNF.length, ZMod lSNF[i]) ≃+ A :=
    ({ toFun := fun f i ↦ ZMod.ringEquivCongr (hlSNF_get' i) (f (Fin.cast hlSNF_len.symm i))
       invFun := fun f i ↦ ZMod.ringEquivCongr (hlSNF_get i).symm (f (Fin.cast hlSNF_len i))
       left_inv := fun f ↦ funext fun i ↦ ringEquivCongr_trans_self
         (hlSNF_get' (Fin.cast hlSNF_len i)) (hlSNF_get i).symm (f i)
       right_inv := fun f ↦ funext fun i ↦ ringEquivCongr_trans_self
         (hlSNF_get (Fin.cast hlSNF_len.symm i)).symm (hlSNF_get' i) (f i)
       map_add' := fun _ _ ↦ funext fun _ ↦ by simp } :
      (∀ i : Fin lSNF.length, ZMod lSNF[i]) ≃+ ∀ i : Fin k, ZMod (aSNF i).natAbs).trans
      (eΛ_pi.symm.trans eA_quot)
  have hd_eq : invariantFactors A = dList := by
    let eA_d : A ≃+ ∀ j : Fin dList.length, ZMod dList[j] :=
      e_lSNF_A.symm.trans (e_unscaled.trans ((piCastListEquiv hc_split).trans e_drop))
    exact invariantFactors_of_list_equiv hd_chain eA_d
  have hrep_len : cList.length - dList.length = k - (invariantFactors A).length := by
    rw [hc_len, hd_eq]
  have hmc_eq : cList.map (m * ·) =
      List.replicate (k - (invariantFactors A).length) m ++
        (invariantFactors A).map (m * ·) := by
    rw [hc_split, List.map_append, List.map_replicate, mul_one, hrep_len, hd_eq]
  let eB_lifted : B ≃+ LiftedGroup A m k := by
    let step1 : B ≃+ ∀ i : Fin lSNF.length, ZMod (m * lSNF[i]) :=
      eB_pi.trans
        { toFun := fun f i ↦ ZMod.ringEquivCongr (congrArg (m * ·) (hlSNF_get i).symm)
            (f (Fin.cast hlSNF_len i))
          invFun := fun f i ↦ ZMod.ringEquivCongr (congrArg (m * ·) (hlSNF_get' i))
            (f (Fin.cast hlSNF_len.symm i))
          left_inv := fun f ↦ funext fun i ↦ ringEquivCongr_trans_self
            (congrArg (m * ·) (hlSNF_get (Fin.cast hlSNF_len.symm i)).symm)
            (congrArg (m * ·) (hlSNF_get' i)) (f i)
          right_inv := fun f ↦ funext fun i ↦ ringEquivCongr_trans_self
            (congrArg (m * ·) (hlSNF_get' (Fin.cast hlSNF_len i)))
            (congrArg (m * ·) (hlSNF_get i).symm) (f i)
          map_add' := fun _ _ ↦ funext fun _ ↦ by simp }
    let step2 : (∀ i : Fin lSNF.length, ZMod (m * lSNF[i])) ≃+
        ∀ i : Fin (List.replicate (k - (invariantFactors A).length) m ++
          (invariantFactors A).map (m * ·)).length,
          ZMod (List.replicate (k - (invariantFactors A).length) m ++
            (invariantFactors A).map (m * ·))[i] :=
      e_scaled.trans ((piMapMulEquiv cList m).trans (piCastListEquiv hmc_eq))
    let step3 : LiftedGroup A m k ≃+
        ∀ i : Fin (List.replicate (k - (invariantFactors A).length) m ++
          (invariantFactors A).map (m * ·)).length,
          ZMod (List.replicate (k - (invariantFactors A).length) m ++
            (invariantFactors A).map (m * ·))[i] :=
      (liftedGroupAddEquiv A m k).trans
        (((piReplicateZModEquiv (k := k - (invariantFactors A).length) (m := m)).prodCongr
          (piMapMulEquiv (invariantFactors A) m)).trans piAppendAddEquiv)
    exact (step1.trans step2).trans step3.symm
  let mkB : (Fin k → ℤ) →+ B := Submodule.mkQ mΛ
  let ε : Fin k → (Fin k → ℤ) := fun i ↦ Pi.single i 1
  let uB : Fin k → B := fun i ↦ mkB (ε i)
  have hmΛ_sub_mZ : ∀ z ∈ mΛ, ∀ i : Fin k, (m : ℤ) ∣ z i := by
    intro z hz i
    obtain ⟨w, _, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists z (m : ℤ) Λ).mp hz
    exact ⟨w i, rfl⟩
  have huB_inj : Function.Injective uB := by
    intro i j hij
    by_contra hne
    have hdiff : ε i - ε j ∈ mΛ := (Submodule.Quotient.eq mΛ).mp hij
    have hdvd := hmΛ_sub_mZ (ε i - ε j) hdiff i
    have heval : (ε i - ε j) i = 1 := by simp [ε, hne]
    rw [heval] at hdvd
    have h1 : m ≤ 1 := Nat.le_of_dvd Nat.one_pos (Int.ofNat_dvd.mp hdvd)
    omega
  have huB_gen : AddSubgroup.closure (Set.range uB) = ⊤ := by
    rw [eq_top_iff]
    rintro b -
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective mΛ b
    have hz : z = ∑ i : Fin k, z i • ε i := by
      ext j; simp [ε, Pi.single_apply]
    change mkB z ∈ AddSubgroup.closure (Set.range uB)
    rw [hz, map_sum]
    refine AddSubgroup.sum_mem _ fun i _ ↦ ?_
    rw [map_zsmul]
    exact AddSubgroup.zsmul_mem _
      (AddSubgroup.subset_closure (Set.mem_range_self i)) (z i)
  let mult : Fin k → ℕ := fun i ↦ m * (t i + 1) - 1
  have hmult_pos : ∀ i : Fin k, 0 < mult i := fun i ↦ by
    have : 2 ≤ m * (t i + 1) := by nlinarith
    dsimp only [mult]; omega
  have hsum_mult : ∑ i : Fin k, mult i = m * (L + k) - k := by
    have h1 : ∑ i : Fin k, mult i + k = m * (L + k) := by
      calc ∑ i : Fin k, mult i + k
          = ∑ i : Fin k, (m * (t i + 1) - 1) + ∑ _ : Fin k, 1 := by simp [mult]
        _ = ∑ i : Fin k, (m * (t i + 1) - 1 + 1) := Finset.sum_add_distrib.symm
        _ = ∑ i : Fin k, m * (t i + 1) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              have : 1 ≤ m * (t i + 1) := by nlinarith
              omega
        _ = m * ∑ i : Fin k, (t i + 1) := (Finset.mul_sum _ _ _).symm
        _ = m * (L + k) := by rw [Finset.sum_add_distrib, hL]; simp
    omega
  let sigType := Σ i : Fin k, Fin (mult i)
  have hcard_sig : Fintype.card sigType = m * (L + k) - k := by
    rw [Fintype.card_sigma]
    simpa only [Fintype.card_fin] using hsum_mult
  let sigEquiv : Fin (m * (L + k) - k) ≃ sigType :=
    (Fintype.equivFinOfCardEq hcard_sig).symm
  let SB : Fin (m * (L + k) - k) → B := fun idx ↦ uB (sigEquiv idx).1
  have hSB_range : Set.range SB = Set.range uB := by
    ext b
    simp only [Set.mem_range, SB]
    constructor
    · rintro ⟨idx, rfl⟩; exact ⟨(sigEquiv idx).1, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨sigEquiv.symm ⟨i, ⟨0, hmult_pos i⟩⟩, by simp⟩
  have hSB_zf : IsZeroSumFree SB := by
    rw [isZeroSumFree_iff]
    intro V hVne hVsum
    let V' : Finset sigType := V.map sigEquiv.toEmbedding
    let c : Fin k → ℕ :=
      fun i ↦ (Finset.univ.filter fun x : Fin (mult i) ↦ (⟨i, x⟩ : sigType) ∈ V').card
    have hc_le : ∀ i : Fin k, c i ≤ m * (t i + 1) - 1 := fun i ↦ by
      calc c i ≤ Fintype.card (Fin (mult i)) := Finset.card_le_univ _
        _ = m * (t i + 1) - 1 := Fintype.card_fin _
    have hc_card : ∀ i : Fin k, (V'.filter fun p ↦ p.1 = i).card = c i := fun i ↦ by
      let emb : Fin (mult i) ↪ sigType :=
        ⟨fun x ↦ ⟨i, x⟩, fun _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2⟩
      have himg : (Finset.univ.filter fun x : Fin (mult i) ↦ (⟨i, x⟩ : sigType) ∈ V').map emb =
          V'.filter fun p ↦ p.1 = i := by
        ext ⟨j, x⟩
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, emb]
        constructor
        · rintro ⟨x', hx', hmk⟩
          rcases Sigma.mk.inj_iff.mp hmk with ⟨rfl, hx_eq⟩
          cases eq_of_heq hx_eq
          exact ⟨hx', rfl⟩
        · rintro ⟨hmem, rfl⟩
          exact ⟨x, hmem, rfl⟩
      rw [← himg, Finset.card_map]
    have hsum_uB : ∑ i : Fin k, c i • uB i = 0 := by
      have hmap : ∑ idx ∈ V, SB idx = ∑ p ∈ V', uB p.1 := by
        simp [V', SB, Finset.sum_map]
      have hV'0 : ∑ p ∈ V', uB p.1 = 0 := hmap.symm.trans hVsum
      have hfib : (∑ i : Fin k, ∑ p ∈ V' with p.1 = i, uB p.1) = ∑ p ∈ V', uB p.1 :=
        Finset.sum_fiberwise_of_maps_to (s := V') (t := Finset.univ) (g := Sigma.fst)
          (fun _ _ ↦ Finset.mem_univ _) (fun p : sigType ↦ uB p.1)
      rw [← hV'0, ← hfib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      calc c i • uB i
          = ∑ _ ∈ V'.filter (fun p : sigType ↦ p.1 = i), uB i := by
              rw [← hc_card i, Finset.sum_const]
        _ = ∑ p ∈ V'.filter (fun p : sigType ↦ p.1 = i), uB p.1 :=
              Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
    have hmem_mΛ : (∑ i : Fin k, (c i : ℤ) • ε i) ∈ mΛ := by
      have hmk0 : mkB (∑ i : Fin k, (c i : ℤ) • ε i) = 0 := by
        rw [map_sum]
        have hstep : ∀ i : Fin k, mkB ((c i : ℤ) • ε i) = c i • uB i := fun i ↦ by
          rw [map_zsmul, natCast_zsmul]
        simp_rw [hstep]
        exact hsum_uB
      exact (Submodule.Quotient.mk_eq_zero mΛ).mp hmk0
    have hc_dvd : ∀ i : Fin k, m ∣ c i := fun i ↦ by
      have hdvd_z := hmΛ_sub_mZ _ hmem_mΛ i
      have heval : (∑ j : Fin k, (c j : ℤ) • ε j) i = (c i : ℤ) := by
        simp [ε, Pi.single_apply]
      rw [heval] at hdvd_z
      exact Int.ofNat_dvd.mp hdvd_z
    choose a ha using hc_dvd
    have ha_le : ∀ i : Fin k, a i ≤ t i := fun i ↦ by
      have h1 := hc_le i
      rw [ha i] at h1
      have hm_pos : 1 ≤ m * (t i + 1) := by nlinarith
      have hlt : m * a i < m * (t i + 1) := by omega
      have := Nat.lt_of_mul_lt_mul_left hlt
      omega
    have ha_sum_zero : ∑ i : Fin k, a i • g i = 0 := by
      obtain ⟨u_vec, hu_Λ, hmu⟩ :=
        (Submodule.mem_smul_pointwise_iff_exists _ (m : ℤ) Λ).mp hmem_mΛ
      have hu_eq : u_vec = ∑ i : Fin k, (a i : ℤ) • ε i := by
        ext i
        have hi := congrFun hmu i
        have hlhs : ((m : ℤ) • u_vec) i = (m : ℤ) * u_vec i := rfl
        have hrhs1 : (∑ j : Fin k, (c j : ℤ) • ε j) i = (c i : ℤ) := by
          simp [ε, Pi.single_apply]
        have hrhs2 : (∑ j : Fin k, (a j : ℤ) • ε j) i = (a i : ℤ) := by
          simp [ε, Pi.single_apply]
        rw [hlhs, hrhs1] at hi
        rw [hrhs2]
        exact mul_left_cancel₀ hm_ne (hi.trans (by rw [ha i]; push_cast; rfl))
      have hφ0 : φ u_vec = 0 := hu_Λ
      rw [hu_eq, map_sum] at hφ0
      have hφ_eps : ∀ i : Fin k, φ ((a i : ℤ) • ε i) = a i • g i := fun i ↦ by
        rw [map_zsmul, natCast_zsmul]
        simp [φ, ε, Pi.single_apply]
      simp_rw [hφ_eps] at hφ0
      exact hφ0
    have ha_zero : a = 0 := by
      by_contra hane
      exact hT a ha_le hane ha_sum_zero
    have hc_zero : ∀ i : Fin k, c i = 0 := fun i ↦ by
      have hai : a i = 0 := congrFun ha_zero i
      rw [ha i, hai, mul_zero]
    obtain ⟨idx₀, hidx₀⟩ := hVne
    let p₀ := sigEquiv idx₀
    have hp₀_mem : p₀ ∈ V' := Finset.mem_map.mpr ⟨idx₀, hidx₀, rfl⟩
    have hc_pos : 0 < c p₀.1 := by
      rw [← hc_card p₀.1]
      exact Finset.card_pos.mpr ⟨p₀, Finset.mem_filter.mpr ⟨hp₀_mem, rfl⟩⟩
    have hcz := hc_zero p₀.1
    omega
  refine ⟨eB_lifted ∘ uB, eB_lifted ∘ SB, eB_lifted.injective.comp huB_inj, ?_, ?_,
    eB_lifted.isZeroSumFree_comp_iff.mpr hSB_zf⟩
  · rw [eq_top_iff]
    rintro x -
    have hxB : eB_lifted.symm x ∈ AddSubgroup.closure (Set.range uB) := by
      rw [huB_gen]; trivial
    have hmap_mem := AddSubgroup.mem_map_of_mem eB_lifted.toAddMonoidHom hxB
    rw [AddMonoidHom.map_closure] at hmap_mem
    have hx_eq : eB_lifted.toAddMonoidHom (eB_lifted.symm x) = x := eB_lifted.apply_symm_apply x
    rw [hx_eq] at hmap_mem
    simpa [Set.range_comp] using hmap_mem
  · rw [Set.range_comp, Set.range_comp, hSB_range]

/-- Quantitative rank and Davenport-excess conclusions of the general lifting theorem
(`\label{thm:lifting}`) in $\mathbb{Z}$. -/
theorem davenportExcess_liftedGroup_int {A : Type*} [AddCommGroup A] [Finite A]
    {k : ℕ} {g : Fin k → A}
    (hg_gen : AddSubgroup.closure (Set.range g) = ⊤) (t : Fin k → ℕ)
    {L : ℕ} (hL : ∑ i : Fin k, t i = L)
    (hT : ∀ a : Fin k → ℕ, (∀ i, a i ≤ t i) → a ≠ 0 → ∑ i : Fin k, a i • g i ≠ 0)
    {m : ℕ} [NeZero m] (hm : 2 ≤ m) :
    AddGroup.rank (LiftedGroup A m k) = k ∧
      (m : ℤ) * ((L : ℤ) - ((invariantFactorDavenportBound A : ℤ) - 1)) ≤
        ((davenportConstant (LiftedGroup A m k) -
          invariantFactorDavenportBound (LiftedGroup A m k) : ℕ) : ℤ) := by
  classical
  have hk_ge : AddGroup.rank A ≤ k := by
    let S : Finset A := Finset.univ.image g
    have hS : AddSubgroup.closure (S : Set A) = ⊤ := by
      simpa [S] using hg_gen
    exact (AddGroup.rank_le hS).trans (Finset.card_image_le.trans (by simp))
  have hrk := rank_liftedGroup A hm hk_ge
  obtain ⟨u, S, _, _, _, hSzf⟩ := exists_liftedGroup_zeroSumFree hg_gen t hL hT hm
  have hlt := lt_davenportConstant_iff.mpr ⟨S, hSzf⟩
  have hbound := invariantFactorDavenportBound_liftedGroup A hm hk_ge
  have hd_pos := one_le_invariantFactorDavenportBound A
  have hd_le := invariantFactorDavenportBound_le_davenportConstant (LiftedGroup A m k)
  refine ⟨hrk, ?_⟩
  have hlen_pos : k ≤ m * (L + k) := by
    calc k ≤ 1 * (L + k) := by omega
      _ ≤ m * (L + k) := Nat.mul_le_mul_right _ (by omega)
  have hk_bound : k ≤ m * (invariantFactorDavenportBound A - 1 + k) := by
    calc k ≤ 1 * (invariantFactorDavenportBound A - 1 + k) := by omega
      _ ≤ m * (invariantFactorDavenportBound A - 1 + k) := Nat.mul_le_mul_right _ (by omega)
  zify [hd_le]
  rw [hbound]
  have hlt_z : ((m * (L + k) - k + 1 : ℕ) : ℤ) ≤ (davenportConstant (LiftedGroup A m k) : ℤ) := by
    exact_mod_cast (Nat.succ_le_of_lt hlt)
  have h1 : ((m * (L + k) - k + 1 : ℕ) : ℤ) = (m : ℤ) * (L + k) - k + 1 := by
    zify [hlen_pos]
  have h2 : ((m * (invariantFactorDavenportBound A - 1 + k) - k + 1 : ℕ) : ℤ) =
      (m : ℤ) * ((invariantFactorDavenportBound A : ℤ) - 1 + k) - k + 1 := by
    zify [hk_bound, hd_pos]
  linarith

/-- Natural-number Davenport excess bound of the general lifting theorem (`\label{thm:lifting}`):
$\delta(A_{m,k}) \ge m (L - (D^*(A) - 1))$ (with natural-number truncation on the left). -/
theorem davenportExcess_liftedGroup {A : Type*} [AddCommGroup A] [Finite A]
    {k : ℕ} {g : Fin k → A}
    (hg_gen : AddSubgroup.closure (Set.range g) = ⊤) (t : Fin k → ℕ)
    {L : ℕ} (hL : ∑ i : Fin k, t i = L)
    (hT : ∀ a : Fin k → ℕ, (∀ i, a i ≤ t i) → a ≠ 0 → ∑ i : Fin k, a i • g i ≠ 0)
    {m : ℕ} [NeZero m] (hm : 2 ≤ m) :
    m * (L - (invariantFactorDavenportBound A - 1)) ≤
      davenportConstant (LiftedGroup A m k) -
        invariantFactorDavenportBound (LiftedGroup A m k) := by
  by_cases hLd : invariantFactorDavenportBound A - 1 ≤ L
  · have h := (davenportExcess_liftedGroup_int hg_gen t hL hT hm).2
    have hd_pos := one_le_invariantFactorDavenportBound A
    have lhs_eq : ((m * (L - (invariantFactorDavenportBound A - 1)) : ℕ) : ℤ) =
        (m : ℤ) * ((L : ℤ) - ((invariantFactorDavenportBound A : ℤ) - 1)) := by
      zify [hLd, hd_pos]
    exact_mod_cast lhs_eq.trans_le h
  · have hsub : L - (invariantFactorDavenportBound A - 1) = 0 := by omega
    rw [hsub, mul_zero]
    exact Nat.zero_le _

/-! ### 2. Seed corollary and Baayen example (`\label{cor:any-seed}`, `\label{rem:seed}`) -/

/-- **Seed corollary** (`\label{cor:any-seed}`): let $A$ be a finite abelian group with positive
Davenport excess $\delta(A) > 0$, let $T : \mathrm{Fin}\,(D(A) - 1) \to A$ be a zero-sum-free
sequence of maximum length $d(A) = D(A) - 1$, and put $k = |\mathrm{supp}(T)|$. Then for every
integer $M > 0$, there exists a finite abelian group $G_M$ with $\mathrm{rank}(G_M) = k$ and
$\delta(G_M) > M$. -/
theorem exists_rank_eq_and_lt_davenportExcess_of_pos {A : Type*} [AddCommGroup A] [Finite A]
    [DecidableEq A] (hpos : 0 < davenportConstant A - invariantFactorDavenportBound A)
    {T : Fin (davenportConstant A - 1) → A} (hT : IsZeroSumFree T)
    {M : ℕ} (hM : 0 < M) :
    ∃ (GM : Type) (_ : AddCommGroup GM) (_ : Finite GM) (_ : Nontrivial GM),
      AddGroup.rank GM = (Finset.univ.image T).card ∧
        M < davenportConstant GM - invariantFactorDavenportBound GM := by
  let supp : Finset A := Finset.univ.image T
  have hd_pos : 1 ≤ davenportConstant A := one_le_davenportConstant A
  have hgen : AddSubgroup.closure (supp : Set A) = ⊤ := by
    rw [eq_top_iff]
    rintro x -
    by_cases hx0 : x = 0
    · subst hx0; exact AddSubgroup.zero_mem _
    · have hsubsum : ∃ S : Finset (Fin (davenportConstant A - 1)),
          S.Nonempty ∧ ∑ i ∈ S, T i = -x := by
        by_contra! hno
        let T1 : Fin (davenportConstant A - 1 + 1) → A := Fin.cons x T
        have hT1_zf : IsZeroSumFree T1 := by
          rw [isZeroSumFree_iff]
          intro S hSne hSsum
          by_cases h0 : (0 : Fin (davenportConstant A - 1 + 1)) ∈ S
          · let S_tail : Finset (Fin (davenportConstant A - 1)) :=
              Finset.univ.filter fun i ↦ i.succ ∈ S
            have hdecomp : S = insert 0 (S_tail.map ⟨Fin.succ, Fin.succ_injective _⟩) := by
              ext j
              simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
                true_and, Function.Embedding.coeFn_mk, S_tail]
              refine Fin.cases ?_ (fun i ↦ ?_) j
              · simp [h0]
              · simp
            have h0_not : (0 : Fin (davenportConstant A - 1 + 1)) ∉
                S_tail.map ⟨Fin.succ, Fin.succ_injective _⟩ := by simp
            rw [hdecomp, Finset.sum_insert h0_not, Finset.sum_map] at hSsum
            change x + ∑ i ∈ S_tail, T i = 0 at hSsum
            by_cases hSt_ne : S_tail.Nonempty
            · exact hno S_tail hSt_ne (eq_neg_of_add_eq_zero_right hSsum)
            · rw [Finset.not_nonempty_iff_eq_empty.mp hSt_ne, Finset.sum_empty, add_zero] at hSsum
              exact hx0 hSsum
          · let S_tail : Finset (Fin (davenportConstant A - 1)) :=
              Finset.univ.filter fun i ↦ i.succ ∈ S
            have hdecomp : S = S_tail.map ⟨Fin.succ, Fin.succ_injective _⟩ := by
              ext j
              simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
                Function.Embedding.coeFn_mk, S_tail]
              refine Fin.cases ?_ (fun i ↦ ?_) j
              · simp [h0]
              · simp
            have hSt_ne : S_tail.Nonempty := by
              obtain ⟨j, hj⟩ := hSne
              rw [hdecomp, Finset.mem_map] at hj
              rcases hj with ⟨i, hi, _⟩
              exact ⟨i, hi⟩
            rw [hdecomp, Finset.sum_map] at hSsum
            exact isZeroSumFree_iff.mp hT S_tail hSt_ne hSsum
        let T' : Fin (davenportConstant A) → A := fun j ↦ T1 (Fin.cast (by omega) j)
        have hT'_zf : IsZeroSumFree T' := by
          rw [isZeroSumFree_iff]
          intro S hSne hSsum
          exact isZeroSumFree_iff.mp hT1_zf
            (S.map ⟨Fin.cast (by omega), Fin.cast_injective _⟩)
            (Finset.map_nonempty.mpr hSne) (by simpa [T', Finset.sum_map] using hSsum)
        exact (lt_irrefl (davenportConstant A)) (lt_davenportConstant_iff.mpr ⟨T', hT'_zf⟩)
      obtain ⟨S, _, hSsum⟩ := hsubsum
      have hneg_mem : -x ∈ AddSubgroup.closure (supp : Set A) := by
        rw [← hSsum]
        exact AddSubgroup.sum_mem _ fun i _ ↦
          AddSubgroup.subset_closure
            (Finset.mem_coe.mpr (Finset.mem_image_of_mem T (Finset.mem_univ i)))
      simpa using AddSubgroup.neg_mem _ hneg_mem
  let k := supp.card
  let eSupp : Fin k ≃ supp := (Fintype.equivFinOfCardEq (by simp [k])).symm
  let g : Fin k → A := fun i ↦ (eSupp i).1
  have hg_inj : Function.Injective g := fun i j hij ↦ eSupp.injective (Subtype.ext hij)
  have hrange_g : Set.range g = (supp : Set A) := by
    ext x
    simp only [Set.mem_range, Finset.mem_coe, g]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (eSupp i).2, fun hx ↦ ⟨eSupp.symm ⟨x, hx⟩, by simp⟩⟩
  have hg_gen : AddSubgroup.closure (Set.range g) = ⊤ := by rwa [hrange_g]
  let t : Fin k → ℕ := fun i ↦ (Finset.univ.filter fun idx ↦ T idx = g i).card
  have hL : ∑ i : Fin k, t i = davenportConstant A - 1 := by
    have hfib : (Finset.univ : Finset (Fin (davenportConstant A - 1))).card =
        ∑ x ∈ supp, (Finset.univ.filter fun idx ↦ T idx = x).card := by
      rw [← Finset.card_eq_sum_card_image]
    have hcard_fin : (Finset.univ : Finset (Fin (davenportConstant A - 1))).card =
        davenportConstant A - 1 := by simp
    rw [hcard_fin] at hfib
    rw [hfib]
    calc ∑ i : Fin k, t i
        = ∑ x : supp, (Finset.univ.filter fun idx ↦ T idx = x.1).card :=
            Equiv.sum_comp eSupp fun x ↦ (Finset.univ.filter fun idx ↦ T idx = x.1).card
      _ = ∑ x ∈ supp, (Finset.univ.filter fun idx ↦ T idx = x).card :=
            Finset.sum_coe_sort supp fun x ↦ (Finset.univ.filter fun idx ↦ T idx = x).card
  have hT_mult : ∀ a : Fin k → ℕ, (∀ i, a i ≤ t i) → a ≠ 0 → ∑ i : Fin k, a i • g i ≠ 0 := by
    intro a ha_le ha_ne ha_sum
    have hex : ∃ i : Fin k, 0 < a i := by
      by_contra! hall
      exact ha_ne (funext fun i ↦ Nat.eq_zero_of_le_zero (hall i))
    have hsub : ∀ i : Fin k, ∃ Si ⊆ Finset.univ.filter (fun idx ↦ T idx = g i), Si.card = a i :=
      fun i ↦ Finset.exists_subset_card_eq (ha_le i)
    choose Si hSi_sub hSi_card using hsub
    let S : Finset (Fin (davenportConstant A - 1)) := Finset.univ.biUnion Si
    have hdisj : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint Si := by
      intro i _ j _ hij
      refine Finset.disjoint_left.mpr fun idx h1 h2 ↦ hij ?_
      have hg1 : T idx = g i := (Finset.mem_filter.mp (hSi_sub i h1)).2
      have hg2 : T idx = g j := (Finset.mem_filter.mp (hSi_sub j h2)).2
      exact hg_inj (hg1.symm.trans hg2)
    have hSne : S.Nonempty := by
      obtain ⟨i₀, hi₀⟩ := hex
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (hSi_card i₀ ▸ hi₀)
      exact ⟨x, Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ i₀, hx⟩⟩
    have hSsum : ∑ idx ∈ S, T idx = 0 := by
      rw [Finset.sum_biUnion hdisj]
      calc ∑ i : Fin k, ∑ idx ∈ Si i, T idx
          = ∑ i : Fin k, a i • g i := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              calc ∑ idx ∈ Si i, T idx
                  = ∑ _ ∈ Si i, g i := Finset.sum_congr rfl fun idx hidx ↦
                      (Finset.mem_filter.mp (hSi_sub i hidx)).2
                _ = a i • g i := by simp [hSi_card i, Finset.sum_const]
        _ = 0 := ha_sum
    exact isZeroSumFree_iff.mp hT S hSne hSsum
  let m : ℕ := M + 2
  have hm2 : 2 ≤ m := by omega
  have : NeZero m := ⟨by omega⟩
  have hrk := (davenportExcess_liftedGroup_int hg_gen t hL hT_mult hm2).1
  have hexcess := davenportExcess_liftedGroup hg_gen t hL hT_mult hm2
  have hdiff : davenportConstant A - 1 - (invariantFactorDavenportBound A - 1) =
      davenportConstant A - invariantFactorDavenportBound A := by
    have := one_le_invariantFactorDavenportBound A
    omega
  rw [hdiff] at hexcess
  have hgt : M < m * (davenportConstant A - invariantFactorDavenportBound A) := by
    calc M < M + 2 := by omega
      _ = m * 1 := by simp [m]
      _ ≤ m * (davenportConstant A - invariantFactorDavenportBound A) :=
          Nat.mul_le_mul_left m hpos
  have : Nontrivial A := not_subsingleton_iff_nontrivial.mp fun hsub ↦ by
    have hd1 : davenportConstant A = 1 := davenportConstant_eq_one_iff.mpr hsub
    have hb1 : 1 ≤ invariantFactorDavenportBound A := one_le_invariantFactorDavenportBound A
    omega
  exact ⟨LiftedGroup A m k, inferInstance, inferInstance, inferInstance, hrk, hgt.trans_le hexcess⟩

/-- Exact invariant-factor Davenport bound
$D^*((\mathbb{Z}/2\mathbb{Z})^4 \times \mathbb{Z}/6\mathbb{Z}) = 10$,
i.e., $d^*(A) = 9$ for Baayen's group $A = C_2^4 \oplus C_6$ (`\label{rem:seed}`). -/
theorem invariantFactorDavenportBound_zmod_two_pow_four_prod_six :
    invariantFactorDavenportBound ((Fin 4 → ZMod 2) × ZMod 6) = 10 := by
  have h1 := invariantFactorDavenportBound_wangGroupG (r := 8) (m := 1) (by decide) (by decide)
  have e : WangGroupG 1 8 ≃+ ((Fin 4 → ZMod 2) × ZMod 6) :=
    have : Subsingleton (Fin (8 - 5) → ZMod 1) := inferInstance
    prodSubsingletonLeftAddEquiv
  rw [← invariantFactorDavenportBound_congr e, h1]

private def baayenElem : Fin 8 → (Fin 4 → ZMod 2) × ZMod 6 :=
  ![(0, 1),
    (![1, 0, 0, 0], 2),
    (![0, 1, 0, 0], 2),
    (![0, 0, 1, 0], 2),
    (![0, 0, 0, 1], 2),
    (![0, 1, 1, 1], 2),
    (![1, 0, 1, 1], 2),
    (![1, 1, 0, 1], 2)]

private lemma baayenElem_injective : Function.Injective baayenElem := by decide

private lemma baayen_decomp (v : Fin 4 → ZMod 2) (c : ZMod 6) :
    (v, c) = c.val • ((0 : Fin 4 → ZMod 2), (1 : ZMod 6)) +
      ∑ j : Fin 4, (v j).val • (Pi.single j (1 : ZMod 2), (0 : ZMod 6)) := by
  refine Prod.ext (funext fun j ↦ ?_) ?_
  · rw [Prod.fst_add, Prod.smul_fst, smul_zero, zero_add, Prod.fst_sum, Finset.sum_apply]
    rw [Finset.sum_eq_single j]
    · have hsingle : (Pi.single j (1 : ZMod 2) : Fin 4 → ZMod 2) j = 1 := Pi.single_eq_same j 1
      change v j = (v j).val • (Pi.single j (1 : ZMod 2) : Fin 4 → ZMod 2) j
      rw [hsingle, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    · intro i _ hij; simp [hij]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · rw [Prod.snd_add, Prod.smul_snd, Prod.snd_sum]
    simp [nsmul_eq_mul]

private lemma baayen_closure_eq_top : AddSubgroup.closure (Set.range baayenElem) = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨v, c⟩ -
  have he_mem : ((0 : Fin 4 → ZMod 2), (1 : ZMod 6)) ∈
      AddSubgroup.closure (Set.range baayenElem) :=
    AddSubgroup.subset_closure ⟨0, rfl⟩
  have hy_eq : ∀ j : Fin 4, (Pi.single j (1 : ZMod 2), (0 : ZMod 6)) =
      baayenElem ⟨j.1 + 1, by omega⟩ - (2 : ℕ) • ((0 : Fin 4 → ZMod 2), (1 : ZMod 6)) := by decide
  have hy_mem : ∀ j : Fin 4, (Pi.single j (1 : ZMod 2), (0 : ZMod 6)) ∈
      AddSubgroup.closure (Set.range baayenElem) := fun j ↦ by
    rw [hy_eq j]
    exact AddSubgroup.sub_mem _ (AddSubgroup.subset_closure ⟨⟨j.1 + 1, by omega⟩, rfl⟩)
      (AddSubgroup.nsmul_mem _ he_mem 2)
  rw [baayen_decomp v c]
  exact AddSubgroup.add_mem _ (AddSubgroup.nsmul_mem _ he_mem c.val)
    (AddSubgroup.sum_mem _ fun j _ ↦ AddSubgroup.nsmul_mem _ (hy_mem j) (v j).val)

private lemma baayen_mult_zero_sum_free {a : Fin 8 → ℕ}
    (ha_le : ∀ i : Fin 8, a i ≤ (![3, 1, 1, 1, 1, 1, 1, 1] : Fin 8 → ℕ) i)
    (ha_sum : ∑ i : Fin 8, a i • baayenElem i = 0) : a = 0 := by
  let v : Module.Basis (Fin 4) (ZMod 2) (Fin 4 → ZMod 2) := Pi.basisFun (ZMod 2) (Fin 4)
  let wList : Fin 7 → (Fin 4 → ZMod 2) :=
    ![v 0, v 1, v 2, v 3, v 1 + v 2 + v 3, v 0 + v 2 + v 3, v 0 + v 1 + v 3]
  have hw_eq : ∀ k : Fin 7, wList k = (baayenElem k.succ).1 := by
    intro k
    fin_cases k <;> ext j <;> fin_cases j <;> simp [wList, v, baayenElem, Pi.basisFun_apply]
  have hw_inj : Function.Injective wList := by
    intro k₁ k₂ hk
    exact Fin.succ_injective _ (baayenElem_injective (Prod.ext
      ((hw_eq k₁).symm.trans (hk.trans (hw_eq k₂)))
      (by fin_cases k₁ <;> fin_cases k₂ <;> rfl)))
  let S_idx : Finset (Fin 7) := Finset.univ.filter fun k ↦ a k.succ = 1
  let B : Finset (Fin 4 → ZMod 2) := S_idx.image wList
  have hB_sub : B ⊆ binaryOmega v := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
    rw [binaryOmega_def]
    fin_cases k <;> simp [wList]
  have ha_succ_01 : ∀ k : Fin 7, a k.succ = 0 ∨ a k.succ = 1 := fun k ↦ by
    have hk := ha_le k.succ
    have hbound : (![3, 1, 1, 1, 1, 1, 1, 1] : Fin 8 → ℕ) k.succ = 1 := by
      fin_cases k <;> rfl
    rw [hbound] at hk
    omega
  have hB_sum : ∑ x ∈ B, x = 0 := by
    rw [Finset.sum_image (fun k₁ _ k₂ _ hk ↦ hw_inj hk)]
    have hfst : (∑ i : Fin 8, a i • baayenElem i).1 = 0 := by rw [ha_sum]; rfl
    rw [Prod.fst_sum, Fin.sum_univ_succ] at hfst
    have hfst0 : (a 0 • baayenElem 0).1 = 0 := by simp [baayenElem]
    rw [hfst0, zero_add] at hfst
    rw [← hfst, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Prod.smul_fst, hw_eq k]
    rcases ha_succ_01 k with h0 | h1
    · simp [h0]
    · simp [h1]
  have h_card : S_idx.card = ∑ k : Fin 7, a k.succ := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rcases ha_succ_01 k with h0 | h1
    · simp [h0]
    · simp [h1]
  have h_cases : ∑ k : Fin 7, a k.succ = 0 ∨ ∑ k : Fin 7, a k.succ = 4 := by
    rw [← h_card]
    by_cases hSne : S_idx.Nonempty
    · right
      rw [← Finset.card_image_of_injective S_idx hw_inj]
      exact card_eq_four_of_subset_binaryOmega_sum_zero v hB_sub
        (Finset.image_nonempty.mpr hSne) hB_sum
    · left
      rw [Finset.not_nonempty_iff_eq_empty.mp hSne, Finset.card_empty]
  have hsnd : (∑ i : Fin 8, a i • baayenElem i).2 = 0 := by rw [ha_sum]; rfl
  rw [Prod.snd_sum, Fin.sum_univ_succ] at hsnd
  have hsnd0 : (a 0 • baayenElem 0).2 = (a 0 : ZMod 6) := by
    simp [baayenElem, nsmul_eq_mul]
  have hsnd_q : ∀ k : Fin 7, (a k.succ • baayenElem k.succ).2 = (a k.succ : ZMod 6) * 2 := by
    intro k
    have hq2 : (baayenElem k.succ).2 = (2 : ZMod 6) := by fin_cases k <;> rfl
    rw [Prod.smul_snd, hq2, nsmul_eq_mul]
  rw [hsnd0, Finset.sum_congr rfl fun k _ ↦ hsnd_q k] at hsnd
  have h6_div : 6 ∣ a 0 + 2 * ∑ k : Fin 7, a k.succ := by
    have hcast : ((a 0 + 2 * ∑ k : Fin 7, a k.succ : ℕ) : ZMod 6) = 0 := by
      push_cast
      rw [Finset.mul_sum]
      simpa [mul_comm (2 : ZMod 6)] using hsnd
    exact (ZMod.natCast_eq_zero_iff _ 6).mp hcast
  have ha0_le : a 0 ≤ 3 := ha_le 0
  have hsum0 : ∑ k : Fin 7, a k.succ = 0 := by
    rcases h_cases with hh | hh
    · exact hh
    · exfalso; rw [hh] at h6_div; obtain ⟨q, hq⟩ := h6_div; omega
  have ha0_zero : a 0 = 0 := by
    rw [hsum0, mul_zero, add_zero] at h6_div; obtain ⟨q, hq⟩ := h6_div; omega
  funext i
  refine Fin.cases ha0_zero (fun k ↦ ?_) i
  change a k.succ = 0
  have hle : a k.succ ≤ ∑ j : Fin 7, a j.succ :=
    Finset.single_le_sum (f := fun j : Fin 7 ↦ a j.succ) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ k)
  omega

/-- Baayen's group $A = (\mathbb{Z}/2\mathbb{Z})^4 \times \mathbb{Z}/6\mathbb{Z}$ admits a
zero-sum-free sequence of length $10$ whose support has cardinality $8$ and generates $A$
(`\label{rem:seed}`). -/
theorem exists_isZeroSumFree_zmod_two_pow_four_prod_six :
    ∃ T : Fin 10 → (Fin 4 → ZMod 2) × ZMod 6,
      IsZeroSumFree T ∧
      (Finset.univ.image T).card = 8 ∧
      AddSubgroup.closure (Set.range T) = ⊤ := by
  let idxMap : Fin 10 → Fin 8 := ![0, 0, 0, 1, 2, 3, 4, 5, 6, 7]
  let T : Fin 10 → (Fin 4 → ZMod 2) × ZMod 6 := fun i ↦ baayenElem (idxMap i)
  have hsurj_idx : Function.Surjective idxMap := by decide
  have hrange : Set.range T = Set.range baayenElem := hsurj_idx.range_comp baayenElem
  have himg : Finset.univ.image T = Finset.univ.image baayenElem := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, ← Set.mem_range, hrange]
  have hcard : (Finset.univ.image T).card = 8 := by
    rw [himg, Finset.card_image_of_injective _ baayenElem_injective, Finset.card_fin]
  have hgen : AddSubgroup.closure (Set.range T) = ⊤ := by
    rw [hrange]; exact baayen_closure_eq_top
  have hzf : IsZeroSumFree T := by
    rw [isZeroSumFree_iff]
    intro S hSne hSsum
    let a : Fin 8 → ℕ := fun j ↦ (S.filter fun idx : Fin 10 ↦ idxMap idx = j).card
    have ha_le : ∀ j : Fin 8, a j ≤ (![3, 1, 1, 1, 1, 1, 1, 1] : Fin 8 → ℕ) j := fun j ↦ by
      calc a j ≤ ((Finset.univ : Finset (Fin 10)).filter fun idx ↦ idxMap idx = j).card :=
            Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ S))
        _ ≤ (![3, 1, 1, 1, 1, 1, 1, 1] : Fin 8 → ℕ) j := by revert j; decide
    have ha_sum : ∑ j : Fin 8, a j • baayenElem j = 0 := by
      have hfib : (∑ j : Fin 8, ∑ idx ∈ S.filter (fun idx : Fin 10 ↦ idxMap idx = j), T idx) =
          ∑ idx ∈ S, T idx :=
        Finset.sum_fiberwise_of_maps_to (s := S) (t := Finset.univ) (g := idxMap)
          (fun _ _ ↦ Finset.mem_univ _) T
      rw [← hSsum, ← hfib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      calc a j • baayenElem j
          = ∑ _ ∈ S.filter (fun idx : Fin 10 ↦ idxMap idx = j), baayenElem j := by
              simp [a, Finset.sum_const]
        _ = ∑ idx ∈ S.filter (fun idx : Fin 10 ↦ idxMap idx = j), T idx :=
              Finset.sum_congr rfl fun idx hidx ↦ by
                dsimp only [T]; rw [(Finset.mem_filter.mp hidx).2]
    have ha0 := baayen_mult_zero_sum_free ha_le ha_sum
    obtain ⟨idx₀, hidx₀⟩ := hSne
    have hpos : 0 < a (idxMap idx₀) :=
      Finset.card_pos.mpr ⟨idx₀, Finset.mem_filter.mpr ⟨hidx₀, rfl⟩⟩
    have hz : a (idxMap idx₀) = 0 := congrFun ha0 (idxMap idx₀)
    omega
  exact ⟨T, hzf, hcard, hgen⟩

/-- Application of the general lifting construction (`\label{thm:lifting}`) to Baayen's seed
$A = (\mathbb{Z}/2\mathbb{Z})^4 \times \mathbb{Z}/6\mathbb{Z}$ with $k = 8$ (`\label{rem:seed}`):
for every $M > 1$, `LiftedGroup ((Fin 4 → ZMod 2) × ZMod 6) M 8` has rank $8$ and Davenport
excess $\ge M$. -/
theorem davenportExcess_liftedGroup_baayen {M : ℕ} [NeZero M] (hM : 1 < M) :
    AddGroup.rank (LiftedGroup ((Fin 4 → ZMod 2) × ZMod 6) M 8) = 8 ∧
      M ≤ davenportConstant (LiftedGroup ((Fin 4 → ZMod 2) × ZMod 6) M 8) -
        invariantFactorDavenportBound (LiftedGroup ((Fin 4 → ZMod 2) × ZMod 6) M 8) := by
  let t : Fin 8 → ℕ := ![3, 1, 1, 1, 1, 1, 1, 1]
  have hL : ∑ i : Fin 8, t i = 10 := by decide
  have hT_mult : ∀ a : Fin 8 → ℕ, (∀ i, a i ≤ t i) → a ≠ 0 → ∑ i : Fin 8, a i • baayenElem i ≠ 0 :=
    fun a ha_le ha_ne ha_sum ↦ ha_ne (baayen_mult_zero_sum_free ha_le ha_sum)
  have hm2 : 2 ≤ M := by omega
  have hrk := (davenportExcess_liftedGroup_int baayen_closure_eq_top t hL hT_mult hm2).1
  have hex := davenportExcess_liftedGroup baayen_closure_eq_top t hL hT_mult hm2
  rw [invariantFactorDavenportBound_zmod_two_pow_four_prod_six] at hex
  exact ⟨hrk, by simpa using hex⟩

/-- Canonical invariant factors of the lifted Baayen group (`\label{rem:seed}`): for $M > 1$,
`LiftedGroup ((Fin 4 → ZMod 2) × ZMod 6) M 8` has invariant factors
$[M, M, M, 2M, 2M, 2M, 2M, 6M]$. -/
theorem invariantFactors_liftedGroup_baayen {M : ℕ} [NeZero M] (hM : 1 < M) :
    invariantFactors (LiftedGroup ((Fin 4 → ZMod 2) × ZMod 6) M 8) =
      [M, M, M, 2 * M, 2 * M, 2 * M, 2 * M, 6 * M] := by
  have h1 := invariantFactors_wangGroupG (r := 8) (m := 1) (by omega)
  have e : WangGroupG 1 8 ≃+ ((Fin 4 → ZMod 2) × ZMod 6) :=
    have : Subsingleton (Fin (8 - 5) → ZMod 1) := inferInstance
    prodSubsingletonLeftAddEquiv
  have h_inv : invariantFactors ((Fin 4 → ZMod 2) × ZMod 6) = [2, 2, 2, 2, 6] := by
    rw [← invariantFactors_congr e, h1]
    decide
  rw [invariantFactors_liftedGroup ((Fin 4 → ZMod 2) × ZMod 6) (by omega : 2 ≤ M), h_inv]
  change [M, M, M, M * 2, M * 2, M * 2, M * 2, M * 6] =
    [M, M, M, 2 * M, 2 * M, 2 * M, 2 * M, 6 * M]
  simp only [Nat.mul_comm M 2, Nat.mul_comm M 6]

end Papers.arxiv_2609_29878

end
