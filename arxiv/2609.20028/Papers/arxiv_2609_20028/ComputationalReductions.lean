module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nigel P. Byott, Edgar Jasko, "Magma
   Automorphisms and Quasi-Linear Cycle Sets", arXiv:2609.20028,
   https://arxiv.org/abs/2609.20028. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_20028.BasicProps
public import Papers.arxiv_2609_20028.Submagmas
public import Papers.arxiv_2609_20028.CycleStructure
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.Data.Nat.ModEq
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Computational Reductions and Small-Group Verifications

Formalization of Section 6 (Algorithms 6.1–6.4, Table 7 small groups, generator-search
reduction, and prime-order canonical forms) of Nigel P. Byott and Edgar Jasko, *Magma
Automorphisms and Quasi-Linear Cycle Sets* (`arXiv:2609.20028`), using standard Lean axioms only.

## Main declarations

- `alg1_reduction`: soundness and completeness of Algorithm 6.1's filtering conditions.
- `symo_eq_addAutSubgroup_of_card_le_three`, `conjectureHoldsFor_of_card_eq_two_or_three`,
  `addAutSubgroup_zmod2_prod_zmod2`, `conjectureHoldsFor_zmod2_prod_zmod2`: trivial cases where
  $\mathrm{Sym}_0(A) = \mathrm{Aut}_{\mathrm{gp}}(A)$.
- `conjectureHoldsFor_zmod4`, `conjectureHoldsFor_zmod5`: verifications for $C_4$ and $C_5$.
- `autMag_restrict_injective`, `alg2_reduction`, `alg2_generator_reduction`: Algorithm 6.2.
- `addAutSubgroupZModEquivUnits`, `alg3_special_canonical_form`: Algorithm 6.3 normal form.
- `posModSub`, `expPerm`, `alg4_prime_order_canonical_form`: Algorithm 6.4 normal form.
-/

public section

namespace Papers.arxiv_2609_20028

open Equiv

/-! ### Section 6.1: Algorithm 6.1 reduction and small groups -/

section Algorithm1

/-- Soundness and completeness of Algorithm 6.1: Conjecture 1.2 holds for a finite abelian group
$A$ (with any linear order on $\mathrm{Sym}_0(A)$) iff no orbit-minimal $\tau \in \mathrm{Sym}_0(A)$
with $\mathrm{Soc}(A, \tau) = \{0\}$ admits $\sigma \in \mathrm{Aut}_{\mathrm{mag}}(A, \tau)$ with
$\tau \le \sigma$ and $\mathrm{Soc}(A, \sigma) = \{0\}$ (Section 6.1, Algorithm 6.1). -/
theorem alg1_reduction {A : Type*} [AddCommGroup A] [Finite A] (ord : LinearOrder (symo A)) :
    ConjectureHoldsFor A ↔
      ¬ ∃ (τ σ : symo A),
        socle τ = ⊥ ∧
        (∀ α : addAutSubgroup A, ord.le τ (α.1 * τ * α.1⁻¹)) ∧
        ord.le τ σ ∧
        σ ∈ autMag τ ∧
        socle σ = ⊥ := by
  classical
  let : LinearOrder (symo A) := ord
  have : Fintype (symo A) := Fintype.ofFinite (symo A)
  constructor
  · rw [conjectureHoldsFor_def]
    rintro hconj ⟨τ, σ, hτsoc, _, _, hσ, hσsoc⟩
    exact (hconj τ σ hσ).elim (· hτsoc) (· hσsoc)
  · intro hno
    rw [conjectureHoldsFor_iff_not_exists_counterexample]
    rintro ⟨τ₀, hτ₀⟩
    let S : Finset (symo A) := Finset.univ.filter IsCounterexample
    have hS : S.Nonempty := ⟨τ₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ₀⟩⟩
    let τ : symo A := S.min' hS
    have hτ_ce : IsCounterexample τ := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
    have hτ_min : ∀ ρ : symo A, IsCounterexample ρ → τ ≤ ρ := fun ρ hρ ↦
      Finset.min'_le S ρ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hρ⟩)
    rcases (isCounterexample_iff τ).mp hτ_ce with ⟨hτsoc, σ, hσ, hσsoc⟩
    have hσ_ce : IsCounterexample σ :=
      (isCounterexample_iff σ).mpr ⟨hσsoc, τ, (mem_autMag_comm τ σ).mp hσ, hτsoc⟩
    exact hno ⟨τ, σ, hτsoc, fun α ↦ hτ_min _ (isCounterexample_conj_addAut hτ_ce α),
      hτ_min σ hσ_ce, hσ, hσsoc⟩

private theorem add_eq_zero_of_card_le_three_of_ne {A : Type*} [AddCommGroup A] [Fintype A]
    (hcard : Fintype.card A ≤ 3) {a b : A} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    a + b = 0 := by
  classical
  have h3 : ({0, a, b} : Finset A).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hab]; simp [ha.symm, hb.symm]
  have hle := Finset.card_le_univ ({0, a, b} : Finset A)
  have hsub : ({0, a, b} : Finset A) = Finset.univ := Finset.eq_univ_of_card _ (by omega)
  have hmem : a + b ∈ ({0, a, b} : Finset A) := hsub.symm ▸ Finset.mem_univ (a + b)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h0 | ha' | hb'
  · exact h0
  · exact absurd (add_eq_left.mp ha') hb
  · exact absurd (add_eq_right.mp hb') ha

private theorem add_self_eq_of_card_eq_three {A : Type*} [AddCommGroup A] [Fintype A]
    (hcard : Fintype.card A = 3) {a : A} (ha : a ≠ 0) : a + a ≠ 0 ∧ a + a ≠ a := by
  refine ⟨fun h0 ↦ ?_, fun h1 ↦ ha (add_eq_left.mp h1)⟩
  have h1 : addOrderOf a = 1 := Nat.eq_one_of_dvd_coprimes (by decide)
    (addOrderOf_dvd_of_nsmul_eq_zero (by rwa [two_nsmul] : 2 • a = 0))
    (hcard ▸ addOrderOf_dvd_card (x := a))
  have hzero := addOrderOf_nsmul_eq_zero a
  rw [h1, one_nsmul] at hzero
  exact ha hzero

/-- Every permutation fixing $0$ on an abelian group $A$ of order $\le 3$ is an additive group
automorphism (Section 6.1). -/
theorem symo_eq_addAutSubgroup_of_card_le_three {A : Type*} [AddCommGroup A] [Fintype A]
    (h : Fintype.card A ≤ 3) : addAutSubgroup A = ⊤ := by
  classical
  ext τ
  simp only [Subgroup.mem_top, iff_true, mem_addAutSubgroup_iff]
  intro a b
  by_cases ha : a = 0; · subst ha; simp
  by_cases hb : b = 0; · subst hb; simp
  have hτa : τ.1 a ≠ 0 := fun h0 ↦ ha (τ.1.injective (h0.trans (symo_apply_zero τ).symm))
  have hτb : τ.1 b ≠ 0 := fun h0 ↦ hb (τ.1.injective (h0.trans (symo_apply_zero τ).symm))
  by_cases hab : a = b
  · subst hab
    have hcard_ge2 : 2 ≤ Fintype.card A := by
      have h2 : ({0, a} : Finset A).card = 2 := Finset.card_pair (Ne.symm ha)
      have := Finset.card_le_univ ({0, a} : Finset A); omega
    rcases Nat.eq_or_lt_of_le hcard_ge2 with h2 | hgt2
    · have hsub : ({0, a} : Finset A) = Finset.univ :=
        Finset.eq_univ_of_card ({0, a} : Finset A) (by rw [Finset.card_pair (Ne.symm ha), ← h2])
      have haa : a + a = 0 := by
        have hmem : a + a ∈ ({0, a} : Finset A) := hsub.symm ▸ Finset.mem_univ _
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        exact hmem.resolve_right fun h1 ↦ ha (add_eq_left.mp h1)
      have hτa_eq : τ.1 a = a := by
        have hmem : τ.1 a ∈ ({0, a} : Finset A) := hsub.symm ▸ Finset.mem_univ _
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        exact hmem.resolve_left hτa
      rw [haa, hτa_eq, haa, symo_apply_zero]
    · have h3 : Fintype.card A = 3 := by omega
      obtain ⟨haa0, haaa⟩ := add_self_eq_of_card_eq_three h3 ha
      obtain ⟨hτaa0, hτaaa⟩ := add_self_eq_of_card_eq_three h3 hτa
      have hτaa_ne0 : τ.1 (a + a) ≠ 0 := fun h0 ↦
        haa0 (τ.1.injective (h0.trans (symo_apply_zero τ).symm))
      have hτaa_nea : τ.1 (a + a) ≠ τ.1 a := fun h1 ↦ haaa (τ.1.injective h1)
      have hsub : ({0, τ.1 a, τ.1 (a + a)} : Finset A) = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [Finset.card_insert_of_notMem, Finset.card_pair hτaa_nea.symm, h3]
        simp [hτa.symm, hτaa_ne0.symm]
      have hmem : τ.1 a + τ.1 a ∈ ({0, τ.1 a, τ.1 (a + a)} : Finset A) :=
        hsub.symm ▸ Finset.mem_univ _
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      exact (hmem.resolve_left hτaa0 |>.resolve_left hτaaa).symm
  · rw [add_eq_zero_of_card_le_three_of_ne h ha hb hab,
      add_eq_zero_of_card_le_three_of_ne h hτa hτb (fun h1 ↦ hab (τ.1.injective h1)),
      symo_apply_zero]

private theorem top_ne_bot_of_nontrivial {A : Type*} [AddCommGroup A] [Nontrivial A] :
    (⊤ : AddSubgroup A) ≠ ⊥ := fun h ↦ by
  obtain ⟨x, hx⟩ := exists_ne (0 : A)
  exact hx (AddSubgroup.mem_bot.mp (h ▸ AddSubgroup.mem_top x))

/-- Conjecture 1.2 holds vacuously for every abelian group of order $2$ or $3$ (Section 6.1). -/
theorem conjectureHoldsFor_of_card_eq_two_or_three {A : Type*} [AddCommGroup A] [Fintype A]
    (h2 : 2 ≤ Fintype.card A) (h3 : Fintype.card A ≤ 3) : ConjectureHoldsFor A := by
  have : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  rw [conjectureHoldsFor_def]
  intro τ _ _
  have hτ : τ ∈ addAutSubgroup A := by rw [symo_eq_addAutSubgroup_of_card_le_three h3]; trivial
  exact Or.inl (socle_eq_top_iff.mpr hτ ▸ top_ne_bot_of_nontrivial)

private theorem zmod2_prod_zmod2_add_self (x : ZMod 2 × ZMod 2) : x + x = 0 := by
  revert x; decide

private theorem zmod2_prod_zmod2_third (x y z : ZMod 2 × ZMod 2)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    x + y = z := by
  revert x y z; decide

/-- Every permutation fixing $0$ on $C_2 \times C_2$ is an additive group automorphism
(Section 6.1). -/
theorem addAutSubgroup_zmod2_prod_zmod2 : addAutSubgroup (ZMod 2 × ZMod 2) = ⊤ := by
  ext τ
  simp only [Subgroup.mem_top, iff_true, mem_addAutSubgroup_iff]
  intro a b
  by_cases ha : a = 0; · subst ha; simp
  by_cases hb : b = 0; · subst hb; simp
  by_cases hab : a = b
  · subst hab; rw [zmod2_prod_zmod2_add_self, zmod2_prod_zmod2_add_self, symo_apply_zero]
  have hab0 : a + b ≠ 0 := fun h0 ↦ hab (by
    have h1 := congrArg (· + b) h0
    rwa [add_assoc, zmod2_prod_zmod2_add_self, add_zero, zero_add] at h1)
  have hτ0 : ∀ x : ZMod 2 × ZMod 2, x ≠ 0 → τ.1 x ≠ 0 := fun x hx h0 ↦
    hx (τ.1.injective (h0.trans (symo_apply_zero τ).symm))
  exact (zmod2_prod_zmod2_third (τ.1 a) (τ.1 b) (τ.1 (a + b))
    (hτ0 a ha) (hτ0 b hb) (hτ0 (a + b) hab0) (fun h ↦ hab (τ.1.injective h))
    (fun h ↦ hb (add_eq_left.mp (τ.1.injective h).symm))
    (fun h ↦ ha (add_eq_right.mp (τ.1.injective h).symm))).symm

/-- Conjecture 1.2 holds vacuously for $C_2 \times C_2$ (Section 6.1). -/
theorem conjectureHoldsFor_zmod2_prod_zmod2 : ConjectureHoldsFor (ZMod 2 × ZMod 2) := by
  rw [conjectureHoldsFor_def]
  intro τ _ _
  have hτ : τ ∈ addAutSubgroup (ZMod 2 × ZMod 2) := by
    rw [addAutSubgroup_zmod2_prod_zmod2]; trivial
  exact Or.inl (socle_eq_top_iff.mpr hτ ▸ top_ne_bot_of_nontrivial)

/-! ### Direct verifications for $C_4$ and $C_5$ (Table 7) -/

private theorem addAutZMod_apply {n : ℕ} [NeZero n] (α : addAutSubgroup (ZMod n)) (z : ZMod n) :
    α.1.1 z = z * α.1.1 1 := by
  have hnat : ∀ k : ℕ, α.1.1 (k : ZMod n) = (k : ZMod n) * α.1.1 1 := Nat.rec (by simp)
    fun k ih ↦ by push_cast; rw [mem_addAutSubgroup_iff.mp α.2, ih, add_mul, one_mul]
  simpa [ZMod.natCast_zmod_val] using hnat z.val

/-- Canonical isomorphism between $\mathrm{Aut}_{\mathrm{gp}}(\mathrm{ZMod}\,n)$ and
$(\mathrm{ZMod}\,n)^\times$ via evaluation at $1$. -/
def addAutSubgroupZModEquivUnits (n : ℕ) [NeZero n] :
    addAutSubgroup (ZMod n) ≃* (ZMod n)ˣ where
  toFun α :=
    { val := α.1.1 1
      inv := α.1.1.symm 1
      val_inv := by
        have h := addAutZMod_apply α (α.1.1.symm 1)
        rw [Equiv.apply_symm_apply, mul_comm] at h; exact h.symm
      inv_val := by
        have h := addAutZMod_apply α (α.1.1.symm 1)
        rw [Equiv.apply_symm_apply] at h; exact h.symm }
  invFun u :=
    ⟨⟨{ toFun := fun x ↦ x * (u : ZMod n)
        invFun := fun x ↦ x * ((u⁻¹ : (ZMod n)ˣ) : ZMod n)
        left_inv := fun x ↦ by simp [mul_assoc]
        right_inv := fun x ↦ by simp [mul_assoc] }, by simp⟩,
      mem_addAutSubgroup_iff.mpr fun a b ↦ add_mul a b (u : ZMod n)⟩
  left_inv α := by ext z; exact (addAutZMod_apply α z).symm
  right_inv u := by ext; simp
  map_mul' α β := by
    ext; change α.1.1 (β.1.1 1) = α.1.1 1 * β.1.1 1
    rw [addAutZMod_apply α, mul_comm]

@[simp]
theorem addAutSubgroupZModEquivUnits_apply (n : ℕ) [NeZero n] (α : addAutSubgroup (ZMod n)) :
    (addAutSubgroupZModEquivUnits n α : ZMod n) = α.1.1 1 := by rfl

@[simp]
theorem addAutSubgroupZModEquivUnits_symm_apply (n : ℕ) [NeZero n] (u : (ZMod n)ˣ) (x : ZMod n) :
    ((addAutSubgroupZModEquivUnits n).symm u).1.1 x = x * (u : ZMod n) := by rfl

private def mkFn4 (a1 a2 a3 : ZMod 4) (x : ZMod 4) : ZMod 4 :=
  match x.val with | 0 => 0 | 1 => a1 | 2 => a2 | _ => a3

private theorem zmod4_exhaustive (f1 f2 f3 g1 g2 g3 : ZMod 4)
    (hf : ∀ x y : ZMod 4, mkFn4 f1 f2 f3 x = mkFn4 f1 f2 f3 y → x = y)
    (hg : ∀ x y : ZMod 4, mkFn4 g1 g2 g3 x = mkFn4 g1 g2 g3 y → x = y)
    (hmul : ∀ a b : ZMod 4,
      mkFn4 g1 g2 g3 (mkFn4 f1 f2 f3 (b - a) - mkFn4 f1 f2 f3 (-a)) =
        mkFn4 f1 f2 f3 (mkFn4 g1 g2 g3 b - mkFn4 g1 g2 g3 a) -
          mkFn4 f1 f2 f3 (-mkFn4 g1 g2 g3 a)) :
    (∃ a : ZMod 4, a ≠ 0 ∧ ∀ b : ZMod 4, mkFn4 f1 f2 f3 (b + a) =
        mkFn4 f1 f2 f3 b + mkFn4 f1 f2 f3 a) ∨
      (∃ a : ZMod 4, a ≠ 0 ∧ ∀ b : ZMod 4, mkFn4 g1 g2 g3 (b + a) =
        mkFn4 g1 g2 g3 b + mkFn4 g1 g2 g3 a) := by
  revert f1 f2 f3 g1 g2 g3; decide

/-- Conjecture 1.2 holds for $C_4$ (Table 7). -/
theorem conjectureHoldsFor_zmod4 : ConjectureHoldsFor (ZMod 4) := by
  rw [conjectureHoldsFor_def]
  intro τ σ hσ
  have hmk : ∀ (ρ : symo (ZMod 4)) (x : ZMod 4), mkFn4 (ρ.1 1) (ρ.1 2) (ρ.1 3) x = ρ.1 x :=
    fun ρ x ↦ by
      rcases (by decide : ∀ y : ZMod 4, y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3) x with
        rfl | rfl | rfl | rfl
      · exact (symo_apply_zero ρ).symm
      · rfl
      · rfl
      · rfl
  have hres := zmod4_exhaustive (τ.1 1) (τ.1 2) (τ.1 3) (σ.1 1) (σ.1 2) (σ.1 3)
    (fun x y h ↦ τ.1.injective (by rwa [hmk, hmk] at h))
    (fun x y h ↦ σ.1.injective (by rwa [hmk, hmk] at h))
    (fun a b ↦ by simp only [hmk]; simpa only [tauMul_apply] using (mem_autMag_iff.mp hσ) a b)
  rcases hres with ⟨a, ha0, ha⟩ | ⟨a, ha0, ha⟩
  · exact Or.inl fun hbot ↦ ha0 (AddSubgroup.mem_bot.mp
      (hbot ▸ mem_socle_iff.mpr fun b ↦ by simpa only [hmk] using ha b))
  · exact Or.inr fun hbot ↦ ha0 (AddSubgroup.mem_bot.mp
      (hbot ▸ mem_socle_iff.mpr fun b ↦ by simpa only [hmk] using ha b))

private def mkFn5 (a1 a2 a3 a4 : ZMod 5) (x : ZMod 5) : ZMod 5 :=
  match x.val with | 0 => 0 | 1 => a1 | 2 => a2 | 3 => a3 | _ => a4

private theorem zmod5_invol_orbit (f1 f2 f3 f4 : ZMod 5)
    (hinv : ∀ x : ZMod 5, mkFn5 f1 f2 f3 f4 (mkFn5 f1 f2 f3 f4 x) = x)
    (hnotadd : ¬ ∀ a b : ZMod 5,
      mkFn5 f1 f2 f3 f4 (a + b) = mkFn5 f1 f2 f3 f4 a + mkFn5 f1 f2 f3 f4 b) :
    ∃ u v : ZMod 5, u * v = 1 ∧
      let g : ZMod 5 → ZMod 5 := fun x ↦ mkFn5 f1 f2 f3 f4 (x * v) * u
      (g 1 = 1 ∧ g 2 = 2 ∧ g 3 = 4 ∧ g 4 = 3) ∨
      (g 1 = 1 ∧ g 2 = 3 ∧ g 3 = 2 ∧ g 4 = 4) ∨
      (g 1 = 2 ∧ g 2 = 1 ∧ g 3 = 4 ∧ g 4 = 3) := by
  revert f1 f2 f3 f4; decide

private theorem zmod5_rep_check (f1 f2 f3 f4 g1 g2 g3 g4 : ZMod 5)
    (hf : (f1 = 1 ∧ f2 = 2 ∧ f3 = 4 ∧ f4 = 3) ∨
      (f1 = 1 ∧ f2 = 3 ∧ f3 = 2 ∧ f4 = 4) ∨
      (f1 = 2 ∧ f2 = 1 ∧ f3 = 4 ∧ f4 = 3))
    (hg : ∀ x y : ZMod 5, mkFn5 g1 g2 g3 g4 x = mkFn5 g1 g2 g3 g4 y → x = y)
    (hmul : ∀ a b : ZMod 5,
      mkFn5 g1 g2 g3 g4 (mkFn5 f1 f2 f3 f4 (b - a) - mkFn5 f1 f2 f3 f4 (-a)) =
        mkFn5 f1 f2 f3 f4 (mkFn5 g1 g2 g3 g4 b - mkFn5 g1 g2 g3 g4 a) -
          mkFn5 f1 f2 f3 f4 (-mkFn5 g1 g2 g3 g4 a)) :
    ∀ a b : ZMod 5, mkFn5 g1 g2 g3 g4 (a + b) = mkFn5 g1 g2 g3 g4 a + mkFn5 g1 g2 g3 g4 b := by
  have hcheck : ∀ f1 f2 f3 f4 : ZMod 5,
      ((f1 = 1 ∧ f2 = 2 ∧ f3 = 4 ∧ f4 = 3) ∨ (f1 = 1 ∧ f2 = 3 ∧ f3 = 2 ∧ f4 = 4) ∨
        (f1 = 2 ∧ f2 = 1 ∧ f3 = 4 ∧ f4 = 3)) →
      ∀ g1 g2 g3 g4 : ZMod 5,
      (∀ x y : ZMod 5, mkFn5 g1 g2 g3 g4 x = mkFn5 g1 g2 g3 g4 y → x = y) →
      (∀ a b : ZMod 5,
        mkFn5 g1 g2 g3 g4 (mkFn5 f1 f2 f3 f4 (b - a) - mkFn5 f1 f2 f3 f4 (-a)) =
          mkFn5 f1 f2 f3 f4 (mkFn5 g1 g2 g3 g4 b - mkFn5 g1 g2 g3 g4 a) -
            mkFn5 f1 f2 f3 f4 (-mkFn5 g1 g2 g3 g4 a)) →
      ∀ a b : ZMod 5,
        mkFn5 g1 g2 g3 g4 (a + b) = mkFn5 g1 g2 g3 g4 a + mkFn5 g1 g2 g3 g4 b := by
    intro a1 a2 a3 a4 ha
    rcases ha with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> decide
  exact hcheck f1 f2 f3 f4 hf g1 g2 g3 g4 hg hmul

private theorem zmod5_sq_neg_is_add (f1 f2 f3 f4 : ZMod 5)
    (hsq : ∀ x : ZMod 5, mkFn5 f1 f2 f3 f4 (mkFn5 f1 f2 f3 f4 x) = -x) :
    ∀ a b : ZMod 5, mkFn5 f1 f2 f3 f4 (a + b) = mkFn5 f1 f2 f3 f4 a + mkFn5 f1 f2 f3 f4 b := by
  revert f1 f2 f3 f4; decide

private theorem zmod5_cases (y : ZMod 5) : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 := by
  revert y; decide

private theorem zmod5_sq_eq_one_ne_one (x : ZMod 5) (h2 : x ^ 2 = 1) (h1 : x ≠ 1) : x = 4 := by
  revert x; decide

private theorem zmod5_mul_four (x : ZMod 5) : x * 4 = -x := by
  revert x; decide

/-- Conjecture 1.2 holds for $C_5$ (Table 7). -/
theorem conjectureHoldsFor_zmod5 : ConjectureHoldsFor (ZMod 5) := by
  have : Nontrivial (ZMod 5) := ⟨⟨0, 1, by decide⟩⟩
  by_contra hnot
  obtain ⟨τ, hτce, hkind⟩ := exists_counterexample_small_prime_or_isSpecial (p := 5) (d := 1)
    (by decide) (by omega) (by omega) (by omega) hnot
  have hmk : ∀ (ρ : symo (ZMod 5)) (x : ZMod 5),
      mkFn5 (ρ.1 1) (ρ.1 2) (ρ.1 3) (ρ.1 4) x = ρ.1 x := fun ρ x ↦ by
    rcases zmod5_cases x with rfl | rfl | rfl | rfl | rfl
    · exact (symo_apply_zero ρ).symm
    · rfl
    · rfl
    · rfl
    · rfl
  rcases hkind with ⟨hprime, hle⟩ | hsp
  · have hord2 : orderOf τ = 2 := by have := hprime.two_le; omega
    have hinv : ∀ x : ZMod 5, τ.1 (τ.1 x) = x := fun x ↦ by
      have h2 : τ ^ 2 = 1 := hord2 ▸ pow_orderOf_eq_one τ
      simpa [pow_two] using DFunLike.congr_fun (congrArg Subtype.val h2) x
    have hnotadd : ¬ ∀ a b : ZMod 5, τ.1 (a + b) = τ.1 a + τ.1 b := fun hadd ↦
      top_ne_bot_of_nontrivial
        ((socle_eq_top_iff.mpr (mem_addAutSubgroup_iff.mpr hadd)).symm.trans
          ((isCounterexample_iff τ).mp hτce).1)
    obtain ⟨u, v, huv, hrep⟩ := zmod5_invol_orbit (τ.1 1) (τ.1 2) (τ.1 3) (τ.1 4)
      (fun x ↦ by simpa only [hmk] using hinv x)
      (fun h ↦ hnotadd fun a b ↦ by simpa only [hmk] using h a b)
    let u' : (ZMod 5)ˣ := Units.mkOfMulEqOne u v huv
    let α : addAutSubgroup (ZMod 5) := (addAutSubgroupZModEquivUnits 5).symm u'
    let τ' : symo (ZMod 5) := α.1 * τ * α.1⁻¹
    have hτ'_eq : ∀ x : ZMod 5, τ'.1 x = τ.1 (x * v) * u := fun x ↦ by
      simp only [τ', α, symo_mul_apply, symo_inv_apply, addAutSubgroupZModEquivUnits_symm_apply]
      have hinv_u : ((addAutSubgroupZModEquivUnits 5).symm u').1.1.symm x =
          ((addAutSubgroupZModEquivUnits 5).symm u'⁻¹).1.1 x := by rw [map_inv]; rfl
      rw [hinv_u, addAutSubgroupZModEquivUnits_symm_apply]
      have hv : ((u'⁻¹ : (ZMod 5)ˣ) : ZMod 5) = v := by
        have h1 : u * ((u'⁻¹ : (ZMod 5)ˣ) : ZMod 5) = 1 := by simp [u']
        calc ((u'⁻¹ : (ZMod 5)ˣ) : ZMod 5) = 1 * ((u'⁻¹ : (ZMod 5)ˣ) : ZMod 5) := (one_mul _).symm
          _ = (v * u) * ((u'⁻¹ : (ZMod 5)ˣ) : ZMod 5) := by rw [mul_comm v u, huv]
          _ = v * (u * ((u'⁻¹ : (ZMod 5)ˣ) : ZMod 5)) := mul_assoc _ _ _
          _ = v := by rw [h1, mul_one]
      rw [hv]; rfl
    have hrep' : (τ'.1 1 = 1 ∧ τ'.1 2 = 2 ∧ τ'.1 3 = 4 ∧ τ'.1 4 = 3) ∨
        (τ'.1 1 = 1 ∧ τ'.1 2 = 3 ∧ τ'.1 3 = 2 ∧ τ'.1 4 = 4) ∨
        (τ'.1 1 = 2 ∧ τ'.1 2 = 1 ∧ τ'.1 3 = 4 ∧ τ'.1 4 = 3) := by
      simpa only [hmk, ← hτ'_eq] using hrep
    rcases (isCounterexample_iff τ').mp (isCounterexample_conj_addAut hτce α) with ⟨_, σ, hσ, hσsoc⟩
    have hσadd : σ ∈ addAutSubgroup (ZMod 5) := mem_addAutSubgroup_iff.mpr fun a b ↦ by
      simpa only [hmk] using zmod5_rep_check (τ'.1 1) (τ'.1 2) (τ'.1 3) (τ'.1 4)
        (σ.1 1) (σ.1 2) (σ.1 3) (σ.1 4) hrep'
        (fun x y hxy ↦ σ.1.injective (by rwa [hmk, hmk] at hxy))
        (fun x y ↦ by simp only [hmk]; simpa only [tauMul_apply] using (mem_autMag_iff.mp hσ) x y)
        a b
    exact top_ne_bot_of_nontrivial ((socle_eq_top_iff.mpr hσadd).symm.trans hσsoc)
  · rcases (isSpecial_iff τ).mp hsp with ⟨q, e, hq, he, hord, hsocq⟩
    obtain ⟨hadd, hdvd, _, _⟩ := isSpecial_prime_props (p := 5) (by decide) hq he hord hsocq
    have hq2 : q = 2 := by
      have hle4 : q ^ e ≤ 4 := Nat.le_of_dvd (by omega) hdvd
      have hq2le : q ^ 2 ≤ q ^ e := Nat.pow_le_pow_right hq.pos he
      have := hq.two_le; nlinarith
    subst hq2
    have he2 : e = 2 := by
      have hle4 : 2 ^ e ≤ 4 := Nat.le_of_dvd (by omega) hdvd
      have : ¬ (3 ≤ e) := fun h3 ↦ by
        have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) h3; omega
      omega
    subst he2
    have hord2 : orderOf (τ ^ 2) = 2 := by rw [orderOf_pow' τ (by decide), hord]; decide
    have hu_sq : (addAutSubgroupZModEquivUnits 5 ⟨τ ^ 2, hadd⟩ : ZMod 5) = 4 := by
      have h1 : (addAutSubgroupZModEquivUnits 5 ⟨τ ^ 2, hadd⟩) ^ 2 = 1 := by
        rw [← map_pow]
        have hsub : (⟨τ ^ 2, hadd⟩ : addAutSubgroup (ZMod 5)) ^ 2 = 1 := by
          ext x
          have h4 : (τ ^ 2) ^ 2 = 1 := by
            rw [← pow_mul, show 2 * 2 = 2 ^ 2 by rfl, ← hord, pow_orderOf_eq_one]
          exact DFunLike.congr_fun (congrArg Subtype.val h4) x
        rw [hsub, map_one]
      have hne1 : (addAutSubgroupZModEquivUnits 5 ⟨τ ^ 2, hadd⟩ : ZMod 5) ≠ 1 := fun h ↦ by
        have h' : (⟨τ ^ 2, hadd⟩ : addAutSubgroup (ZMod 5)) = 1 :=
          (addAutSubgroupZModEquivUnits 5).injective (Units.ext (by simpa using h))
        have h21 : τ ^ 2 = 1 := congrArg Subtype.val h'
        rw [h21, orderOf_one] at hord2; omega
      exact zmod5_sq_eq_one_ne_one _ (congrArg Units.val h1) hne1
    have hsq : ∀ x : ZMod 5, τ.1 (τ.1 x) = -x := fun x ↦ by
      have h := addAutSubgroupZModEquivUnits_symm_apply 5
        (addAutSubgroupZModEquivUnits 5 ⟨τ ^ 2, hadd⟩) x
      rw [MulEquiv.symm_apply_apply] at h
      have h' : (τ ^ 2).1 x = x * 4 := by simpa [hu_sq] using h
      rw [zmod5_mul_four] at h'
      simpa [pow_two] using h'
    have haddτ : τ ∈ addAutSubgroup (ZMod 5) := mem_addAutSubgroup_iff.mpr fun a b ↦ by
      simpa only [hmk] using zmod5_sq_neg_is_add (τ.1 1) (τ.1 2) (τ.1 3) (τ.1 4)
        (fun x ↦ by simpa only [hmk] using hsq x) a b
    exact top_ne_bot_of_nontrivial
      ((socle_eq_top_iff.mpr haddτ).symm.trans ((isCounterexample_iff τ).mp hτce).1)

end Algorithm1

/-! ### Section 6.2: Algorithm 6.2 (Generator Search Reduction) -/

section Algorithm2

/-- If $S \subseteq A$ generates the pointed magma $(A, \tau)$, then restriction to $S$ is
injective on $\mathrm{Aut}_{\mathrm{mag}}(A, \tau)$ (Section 6.2). -/
theorem autMag_restrict_injective {A : Type*} [AddCommGroup A] {τ : symo A} {S : Set A}
    (hgen : Submagma.closure (tauMagma τ) S = ⊤) :
    Function.Injective (fun (σ : autMag τ) (s : S) ↦ σ.1.1 s.1) := fun σ₁ σ₂ h ↦
  Subtype.ext (autMag_ext_of_closure_eq_top hgen σ₁.2 σ₂.2 fun s hs ↦ congrFun h ⟨s, hs⟩)

/-- Soundness and completeness of Algorithm 6.2's search space: for a finite nontrivial abelian
group $A$, Conjecture 1.2 holds iff no orbit-minimal $\tau \in \mathrm{Sym}_0(A)$ with
$\mathrm{Soc}(A, \tau) = \{0\}$ admits a non-identity $\sigma \in \mathrm{Aut}_{\mathrm{mag}}(A,
\tau)$ with $\mathrm{Soc}(A, \sigma) = \{0\}$ (Section 6.2, Algorithm 6.2). -/
theorem alg2_reduction {A : Type*} [AddCommGroup A] [Finite A] [Nontrivial A]
    (ord : LinearOrder (symo A)) :
    ConjectureHoldsFor A ↔
      ¬ ∃ τ : symo A,
        socle τ = ⊥ ∧
        (∀ α : addAutSubgroup A, ord.le τ (α.1 * τ * α.1⁻¹)) ∧
        ∃ σ ∈ autMag τ, σ ≠ 1 ∧ socle σ = ⊥ := by
  rw [alg1_reduction ord]
  constructor
  · rintro hno ⟨τ, hτsoc, _, σ, hσ, _, hσsoc⟩
    have hconj : ConjectureHoldsFor A := (alg1_reduction ord).mpr hno
    rw [conjectureHoldsFor_def] at hconj
    exact (hconj τ σ hσ).elim (· hτsoc) (· hσsoc)
  · rintro hno ⟨τ, σ, hτsoc, hmin, _, hσ, hσsoc⟩
    have hσne1 : σ ≠ 1 := fun h1 ↦ top_ne_bot_of_nontrivial (by rwa [h1, socle_one] at hσsoc)
    exact hno ⟨τ, hτsoc, hmin, σ, hσ, hσne1, hσsoc⟩

/-- Combined generator-search reduction underlying Algorithm 6.2 (Section 6.2). -/
theorem alg2_generator_reduction {A : Type*} [AddCommGroup A] [Finite A] [Nontrivial A]
    (ord : LinearOrder (symo A)) :
    (∀ (τ : symo A) (S : Set A), Submagma.closure (tauMagma τ) S = ⊤ →
      Function.Injective (fun (σ : autMag τ) (s : S) ↦ σ.1.1 s.1)) ∧
    (ConjectureHoldsFor A ↔
      ¬ ∃ τ : symo A,
        socle τ = ⊥ ∧
        (∀ α : addAutSubgroup A, ord.le τ (α.1 * τ * α.1⁻¹)) ∧
        ∃ σ ∈ autMag τ, σ ≠ 1 ∧ socle σ = ⊥) :=
  ⟨fun _ _ hgen ↦ autMag_restrict_injective hgen, alg2_reduction ord⟩

end Algorithm2

/-! ### Section 6.3.1: Algorithm 6.3 (Special Permutation Normal Form for $A = C_p$) -/

section Algorithm3

private theorem subgroup_eq_of_card_eq_cyclic {G : Type*} [Group G] [Finite G] [IsCyclic G]
    {H₁ H₂ : Subgroup G} (hcard : Nat.card H₁ = Nat.card H₂) : H₁ = H₂ := by
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp ‹IsCyclic G›
  obtain ⟨i, rfl⟩ := Subgroup.exists_zpowers_eq_of_zpowers_eq_top hg H₁
  obtain ⟨j, rfl⟩ := Subgroup.exists_zpowers_eq_of_zpowers_eq_top hg H₂
  have hidx := Nat.eq_of_mul_eq_mul_left (hcard ▸ Nat.card_pos)
    ((hcard ▸ Subgroup.card_mul_index (Subgroup.zpowers (g ^ i))).trans
      (Subgroup.card_mul_index (Subgroup.zpowers (g ^ j))).symm)
  rw [Subgroup.index_zpowers_zpow hg, Subgroup.index_zpowers_zpow hg] at hidx
  exact (Subgroup.zpowers_eq_zpowers_iff' g i j).mpr hidx

private theorem orderOf_pow_eq_of_coprime {G : Type*} [Group G] {g : G} {m : ℕ}
    (hcop : Nat.Coprime m (orderOf g)) : orderOf (g ^ m) = orderOf g := by
  by_cases hm : m = 0
  · subst hm
    have h1 : orderOf g = 1 := (Nat.coprime_zero_left _).mp hcop
    rw [pow_zero, orderOf_one, h1]
  · rw [orderOf_pow' g hm, hcop.symm.gcd_eq_one, Nat.div_one]

/-- Algorithm 6.3 canonical form for special permutations on $C_p$ ($p$ prime): given a fixed
$\alpha \in \mathrm{Aut}_{\mathrm{gp}}(C_p)$ of order $q^{e-1}$ ($q$ prime, $e \ge 2$), every
special counterexample $\tau \in \mathrm{Sym}_0(C_p)$ of order $q^e$ admits a coprime power
$\tau' = \tau^m$ ($\gcd(m, q^e) = 1$) which is still a special counterexample of order $q^e$
satisfying $\tau'^q = \alpha$ (Equation (6.4)), has $(p - 1)/q^e$ cycles each of length $q^e$
(Equation (6.1)), and minimizes the image of $1$ among all powers $\tau'^{1 + q^{e-1}h}$ for
$1 \le h \le q - 1$ (Equation (6.5)). -/
theorem alg3_special_canonical_form {p q e : ℕ} [NeZero p] (hp : Nat.Prime p) (hq : Nat.Prime q)
    (he : 2 ≤ e) {α : symo (ZMod p)} (hα : α ∈ addAutSubgroup (ZMod p))
    (hα_ord : orderOf α = q ^ (e - 1)) {τ : symo (ZMod p)} (hτce : IsCounterexample τ)
    (hτsp : IsSpecial τ) (hτord : orderOf τ = q ^ e) :
    ∃ m : ℕ, Nat.Coprime m (q ^ e) ∧
      let τ' : symo (ZMod p) := τ ^ m
      IsCounterexample τ' ∧
      IsSpecial τ' ∧
      orderOf τ' = q ^ e ∧
      τ' ^ q = α ∧
      (∀ c ∈ τ'.1.cycleFactorsFinset, c.support.card = q ^ e) ∧
      τ'.1.cycleFactorsFinset.card = (p - 1) / q ^ e ∧
      ∀ h : ℕ, 1 ≤ h → h ≤ q - 1 →
        (τ'.1 1).val < ((τ' ^ (1 + q ^ (e - 1) * h)).1 1).val := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have : Nontrivial (ZMod p) := ZMod.nontrivial p
  have hsocq : socle (τ ^ q) ≠ ⊥ := by
    rcases (isSpecial_iff τ).mp hτsp with ⟨q', e', hq', he', hord', hsoc'⟩
    have hqeq : q' = q := (Nat.prime_dvd_prime_iff_eq hq' hq).mp (hq'.dvd_of_dvd_pow
      (by rw [← hτord, hord']; exact dvd_pow_self q' (by omega)))
    exact hqeq ▸ hsoc'
  obtain ⟨hτq_aut, _, _, _⟩ := isSpecial_prime_props hp hq he hτord hsocq
  have hτq_ord : orderOf (τ ^ q) = q ^ (e - 1) := by
    rw [orderOf_pow' τ hq.ne_zero, hτord, Nat.gcd_eq_right (dvd_pow_self q (by omega))]
    exact Nat.div_eq_of_eq_mul_right hq.pos
      (by rw [← pow_succ', Nat.sub_add_cancel (by omega)] : q * q ^ (e - 1) = q ^ e).symm
  have : IsCyclic (addAutSubgroup (ZMod p)) :=
    isCyclic_of_surjective (addAutSubgroupZModEquivUnits p).symm
      (addAutSubgroupZModEquivUnits p).symm.surjective
  let αSub : addAutSubgroup (ZMod p) := ⟨α, hα⟩
  let τqSub : addAutSubgroup (ZMod p) := ⟨τ ^ q, hτq_aut⟩
  have hord_αSub : orderOf αSub = q ^ (e - 1) := (Subgroup.orderOf_coe αSub).symm.trans hα_ord
  have hord_τqSub : orderOf τqSub = q ^ (e - 1) := (Subgroup.orderOf_coe τqSub).symm.trans hτq_ord
  have hsub_eq : Subgroup.zpowers αSub = Subgroup.zpowers τqSub := subgroup_eq_of_card_eq_cyclic
    (by rw [Nat.card_zpowers, Nat.card_zpowers, hord_αSub, hord_τqSub])
  obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp (hsub_eq ▸ Subgroup.mem_zpowers αSub)
  have hord_pos : 0 < orderOf τqSub := hord_τqSub ▸ pow_pos hq.pos _
  let m₀ : ℕ := Int.toNat (z % (orderOf τqSub : ℤ))
  have hm₀_pow : (τ ^ q) ^ m₀ = α := by
    have hz_nn : 0 ≤ z % (orderOf τqSub : ℤ) :=
      Int.emod_nonneg z (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hord_pos))
    exact congrArg Subtype.val (show τqSub ^ m₀ = αSub by
      rw [← zpow_natCast, Int.toNat_of_nonneg hz_nn, zpow_mod_orderOf, hz])
  have hm₀_ne0 : m₀ ≠ 0 := fun h0 ↦ by
    rw [h0, pow_zero] at hm₀_pow
    have h1 : orderOf α = 1 := hm₀_pow ▸ orderOf_one
    rw [hα_ord] at h1; have := one_lt_pow₀ hq.one_lt (show e - 1 ≠ 0 by omega); omega
  have hm₀_cop : Nat.Coprime m₀ (q ^ e) := by
    have hord_m₀ := orderOf_pow' (τ ^ q) hm₀_ne0
    rw [hm₀_pow, hα_ord, hτq_ord] at hord_m₀
    have hgcd1 : Nat.gcd (q ^ (e - 1)) m₀ = 1 := by
      have hmul := Nat.div_mul_cancel (Nat.gcd_dvd_left (q ^ (e - 1)) m₀)
      rw [← hord_m₀] at hmul
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hq.pos _) (by simpa using hmul)
    exact ((hq.coprime_iff_not_dvd.mpr fun hqm ↦ by
      have hqd : q ∣ Nat.gcd (q ^ (e - 1)) m₀ := Nat.dvd_gcd (dvd_pow_self q (by omega)) hqm
      rw [hgcd1] at hqd
      have := Nat.le_of_dvd Nat.one_pos hqd
      have := hq.two_le; omega).symm).pow_right e
  let τ₁ : symo (ZMod p) := τ ^ m₀
  have hτ₁_ord : orderOf τ₁ = q ^ e :=
    (orderOf_pow_eq_of_coprime (hτord.symm ▸ hm₀_cop)).trans hτord
  have hτ₁_q : τ₁ ^ q = α := by change (τ ^ m₀) ^ q = α; rw [← pow_mul, mul_comm, pow_mul, hm₀_pow]
  obtain ⟨h₀, _, hh₀_min⟩ := Finset.exists_min_image (Finset.range q)
    (fun h ↦ ((τ₁ ^ (1 + q ^ (e - 1) * h)).1 1).val) ⟨0, Finset.mem_range.mpr hq.pos⟩
  let k₀ : ℕ := 1 + q ^ (e - 1) * h₀
  have hk₀_cop : Nat.Coprime k₀ (q ^ e) := by
    apply Nat.Coprime.pow_right; rw [Nat.coprime_comm, hq.coprime_iff_not_dvd]; intro hdvd
    have hq_mul : q ∣ q ^ (e - 1) * h₀ := dvd_mul_of_dvd_left (dvd_pow_self q (by omega)) _
    have h1 : q ∣ 1 := (Nat.dvd_add_iff_left hq_mul).mpr hdvd
    have := Nat.le_of_dvd Nat.one_pos h1; have := hq.two_le; omega
  let m : ℕ := m₀ * k₀
  have hm_cop : Nat.Coprime m (q ^ e) := hm₀_cop.mul_left hk₀_cop
  let τ' : symo (ZMod p) := τ ^ m
  have hτ'_eq : τ' = τ₁ ^ k₀ := by simp only [τ', τ₁, m, pow_mul]
  have hτ'_ord : orderOf τ' = q ^ e :=
    (orderOf_pow_eq_of_coprime (hτord.symm ▸ hm_cop)).trans hτord
  have hτ'_q : τ' ^ q = α := by
    rw [hτ'_eq, ← pow_mul, show k₀ * q = q + q ^ e * h₀ by
      dsimp only [k₀]
      rw [add_mul, one_mul, mul_right_comm, ← pow_succ, Nat.sub_add_cancel (by omega)],
      pow_add, pow_mul, ← hτ₁_ord, pow_orderOf_eq_one, one_pow, mul_one, hτ₁_q]
  have hτ'_socq : socle (τ' ^ q) ≠ ⊥ := by
    rw [hτ'_q, socle_eq_top_iff.mpr hα]; exact top_ne_bot_of_nontrivial
  obtain ⟨_, _, hcyc_len, hcyc_card⟩ := isSpecial_prime_props hp hq he hτ'_ord hτ'_socq
  refine ⟨m, hm_cop, isCounterexample_pow_of_coprime hτce (hτord.symm ▸ hm_cop),
    (isSpecial_iff τ').mpr ⟨q, e, hq, he, hτ'_ord, hτ'_socq⟩, hτ'_ord, hτ'_q, hcyc_len, hcyc_card,
    fun h hh1 hhq ↦ ?_⟩
  let h' : ℕ := (h₀ + h) % q
  have hpow_eq : τ' ^ (1 + q ^ (e - 1) * h) = τ₁ ^ (1 + q ^ (e - 1) * h') := by
    rw [hτ'_eq, ← pow_mul, ← pow_mod_orderOf τ₁,
      ← pow_mod_orderOf τ₁ (1 + q ^ (e - 1) * h'), hτ₁_ord]
    congr 1
    change k₀ * (1 + q ^ (e - 1) * h) ≡ 1 + q ^ (e - 1) * h' [MOD q ^ e]
    rw [show k₀ * (1 + q ^ (e - 1) * h) =
        1 + q ^ (e - 1) * (h₀ + h) + q ^ (2 * (e - 1)) * (h₀ * h) by
      dsimp only [k₀]; rw [two_mul, pow_add]; ring]
    have h1 : 1 + q ^ (e - 1) * (h₀ + h) + q ^ (2 * (e - 1)) * (h₀ * h) ≡
        1 + q ^ (e - 1) * (h₀ + h) [MOD q ^ e] := by
      simpa using Nat.ModEq.add_left (1 + q ^ (e - 1) * (h₀ + h))
        (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (pow_dvd_pow q (by omega)) _))
    have h2 : q ^ (e - 1) * (h₀ + h) ≡ q ^ (e - 1) * h' [MOD q ^ e] := by
      let t := (h₀ + h) / q
      have hmul_eq : q ^ (e - 1) * (h₀ + h) = q ^ e * t + q ^ (e - 1) * h' := by
        rw [(Nat.div_add_mod (h₀ + h) q).symm, mul_add, ← mul_assoc, ← pow_succ,
          Nat.sub_add_cancel (by omega)]
      rw [hmul_eq]
      have h0 := Nat.ModEq.add_right (q ^ (e - 1) * h')
        (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right (q ^ e) t))
      rwa [zero_add] at h0
    exact h1.trans (h2.add_left 1)
  have hle : (τ'.1 1).val ≤ ((τ' ^ (1 + q ^ (e - 1) * h)).1 1).val := by
    rw [hpow_eq, hτ'_eq]; exact hh₀_min h' (Finset.mem_range.mpr (Nat.mod_lt _ hq.pos))
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have h1_supp : (1 : ZMod p) ∈ τ'.1.support := Perm.mem_support.mpr fun hfix ↦ by
    have hpow_fix : ∀ n : ℕ, (τ' ^ n).1 1 = 1 :=
      Nat.rec rfl fun n ih ↦ by rw [pow_succ', symo_mul_apply, ih, hfix]
    have hα_val : (addAutSubgroupZModEquivUnits p ⟨α, hα⟩ : ZMod p) = 1 := by
      rw [addAutSubgroupZModEquivUnits_apply]
      change α.1 1 = 1
      rw [← hτ'_q]; exact hpow_fix q
    have hα_sub : (⟨α, hα⟩ : addAutSubgroup (ZMod p)) = 1 :=
      (addAutSubgroupZModEquivUnits p).injective (Units.ext hα_val)
    have hα_eq1 : α = 1 := congrArg Subtype.val hα_sub
    rw [hα_eq1, orderOf_one] at hα_ord
    have := one_lt_pow₀ hq.one_lt (show e - 1 ≠ 0 by omega); omega
  let c := τ'.1.cycleOf 1
  have hc_mem : c ∈ τ'.1.cycleFactorsFinset := Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr h1_supp
  have hc_cyc := (Perm.mem_cycleFactorsFinset_iff.mp hc_mem).1
  have hc_ord : orderOf c = q ^ e := hc_cyc.orderOf.trans (hcyc_len c hc_mem)
  have hc_eq : (c ^ 1) 1 = (c ^ (1 + q ^ (e - 1) * h)) 1 := by
    change ((τ'.1.cycleOf 1) ^ 1) 1 = ((τ'.1.cycleOf 1) ^ (1 + q ^ (e - 1) * h)) 1
    rw [Perm.cycleOf_pow_apply_self, Perm.cycleOf_pow_apply_self, pow_one]
    exact ZMod.val_injective p heq
  have hmod := pow_eq_pow_iff_modEq.mp ((hc_cyc.pow_eq_pow_iff (a := 1)
    (b := 1 + q ^ (e - 1) * h)).mpr
    ⟨1, Perm.mem_support.mp (by rw [Perm.mem_support, Perm.cycleOf_apply_self]
                                exact Perm.mem_support.mp h1_supp), hc_eq⟩)
  rw [hc_ord] at hmod
  have hdvd : q ^ e ∣ q ^ (e - 1) * h :=
    Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' 1 (by simpa using hmod)).symm
  rw [show q ^ e = q ^ (e - 1) * q by rw [← pow_succ, Nat.sub_add_cancel (by omega)]] at hdvd
  have := Nat.le_of_dvd (by omega) ((Nat.mul_dvd_mul_iff_left (pow_pos hq.pos (e - 1))).mp hdvd)
  omega

end Algorithm3

/-! ### Section 6.3.2: Algorithm 6.4 (Prime-Order Exponent-Jump Normal Form for $A = C_p$) -/

section Algorithm4

/-- The least strictly positive residue modulo $m$ of $a - b$ for $a, b \in \mathrm{ZMod}\,m$,
matching the notation $a \ominus b \in \{1, \ldots, m\}$ of Section 6.3.2. -/
def posModSub (m : ℕ) (a b : ZMod m) : ℕ :=
  if (a - b).val = 0 then m else (a - b).val

theorem posModSub_def (m : ℕ) (a b : ZMod m) :
    posModSub m a b = if (a - b).val = 0 then m else (a - b).val := by rfl

@[simp]
theorem posModSub_add_right (m : ℕ) (a b c : ZMod m) :
    posModSub m (a + c) (b + c) = posModSub m a b := by
  simp [posModSub]

theorem posModSub_eq_val_of_ne {m : ℕ} {a b : ZMod m} (hab : a ≠ b) :
    posModSub m a b = (a - b).val := by
  have hne : (a - b).val ≠ 0 := fun h ↦
    hab (sub_eq_zero.mp ((ZMod.val_eq_zero (a - b)).mp h))
  simp [posModSub, hne]

private noncomputable def unitsEquivNeZeroZMod {p : ℕ} (hp : Nat.Prime p) :
    (ZMod p)ˣ ≃ {x : ZMod p // x ≠ 0} := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  exact ⟨fun u ↦ ⟨u.1, u.ne_zero⟩, fun x ↦ Units.mk0 x.1 x.2,
    fun _ ↦ Units.ext rfl, fun _ ↦ Subtype.ext rfl⟩

private noncomputable def zmodExpEquiv {p : ℕ} (hp : Nat.Prime p) (g : (ZMod p)ˣ)
    (hg : orderOf g = p - 1) : ZMod (p - 1) ≃ {x : ZMod p // x ≠ 0} := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have : NeZero (p - 1) := ⟨by have := hp.two_le; omega⟩
  have hinj : Function.Injective (fun u : ZMod (p - 1) ↦ g ^ u.val) := fun u v huv ↦ by
    have hmod := pow_eq_pow_iff_modEq.mp huv
    rw [hg, Nat.ModEq, Nat.mod_eq_of_lt (ZMod.val_lt u), Nat.mod_eq_of_lt (ZMod.val_lt v)] at hmod
    exact ZMod.val_injective (p - 1) hmod
  have hcard : Fintype.card (ZMod (p - 1)) = Fintype.card (ZMod p)ˣ := by
    rw [ZMod.card, ZMod.card_units_eq_totient, Nat.totient_prime hp]
  exact (Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩)).trans
    (unitsEquivNeZeroZMod hp)

private theorem zmodExpEquiv_apply {p : ℕ} (hp : Nat.Prime p) (g : (ZMod p)ˣ)
    (hg : orderOf g = p - 1) (u : ZMod (p - 1)) :
    (zmodExpEquiv hp g hg u : ZMod p) = (g : ZMod p) ^ u.val := by
  simp only [zmodExpEquiv, Equiv.trans_apply, Equiv.ofBijective_apply, unitsEquivNeZeroZMod,
    Equiv.coe_fn_mk, Units.val_pow_eq_pow_val]

/-- The exponent permutation $\lambda \in \mathrm{Sym}(\mathrm{ZMod}(p - 1))$ induced by
$\tau \in \mathrm{Sym}_0(C_p)$ via a primitive root $g \in (\mathrm{ZMod}\,p)^\times$, satisfying
$g^{\lambda(u)} = \tau(g^u)$ (Section 6.3.2, Equations (6.7)–(6.8)). -/
noncomputable def expPerm {p : ℕ} (hp : Nat.Prime p) (g : (ZMod p)ˣ)
    (hg : orderOf g = p - 1) : symo (ZMod p) ≃* Equiv.Perm (ZMod (p - 1)) := by
  classical
  let e := zmodExpEquiv hp g hg
  exact
    { toFun := fun τ ↦
        Equiv.permCongr e.symm (τ.1.subtypePerm fun x ↦ by
          simp only [ne_eq, not_iff_not]
          exact ⟨fun h ↦ τ.1.injective (h.trans (symo_apply_zero τ).symm),
            fun h ↦ h ▸ symo_apply_zero τ⟩)
      invFun := fun lam ↦
        ⟨{ toFun := fun x ↦ if hx : x = 0 then 0 else (e (lam (e.symm ⟨x, hx⟩))).1
           invFun := fun x ↦ if hx : x = 0 then 0 else (e (lam.symm (e.symm ⟨x, hx⟩))).1
           left_inv := fun x ↦ by
             by_cases hx : x = 0
             · simp [hx]
             · simp [hx, (e _).2]
           right_inv := fun x ↦ by
             by_cases hx : x = 0
             · simp [hx]
             · simp [hx, (e _).2] }, by simp⟩
      left_inv := fun τ ↦ by
        ext x
        by_cases hx : x = 0
        · subst hx; simp
        · simp [hx, Equiv.permCongr_apply]
      right_inv := fun lam ↦ by
        ext u
        simp only [Equiv.permCongr_apply, Equiv.symm_symm]
        apply e.injective
        apply Subtype.ext
        simp only [Perm.subtypePerm_apply, Equiv.coe_fn_mk, (e u).2, ↓reduceDIte,
          Subtype.coe_eta, Equiv.symm_apply_apply]
      map_mul' := fun τ₁ τ₂ ↦ by
        ext u
        simp only [Equiv.permCongr_apply, Equiv.symm_symm, Perm.mul_apply, Perm.subtypePerm_apply,
          Equiv.apply_symm_apply, symo_mul_apply] }

theorem expPerm_spec {p : ℕ} (hp : Nat.Prime p) (g : (ZMod p)ˣ)
    (hg : orderOf g = p - 1) (τ : symo (ZMod p)) (u : ZMod (p - 1)) :
    (g : ZMod p) ^ (expPerm hp g hg τ u).val = τ.1 ((g : ZMod p) ^ u.val) := by
  rw [← zmodExpEquiv_apply hp g hg, ← zmodExpEquiv_apply hp g hg u]
  simp only [expPerm, MulEquiv.coe_mk, Equiv.coe_fn_mk, Equiv.permCongr_apply, Equiv.symm_symm,
    Equiv.apply_symm_apply, Perm.subtypePerm_apply]

theorem mem_support_expPerm_iff {p : ℕ} [NeZero p] [NeZero (p - 1)] (hp : Nat.Prime p)
    (g : (ZMod p)ˣ) (hg : orderOf g = p - 1) (τ : symo (ZMod p)) (u : ZMod (p - 1)) :
    u ∈ (expPerm hp g hg τ).support ↔ (g : ZMod p) ^ u.val ∈ τ.1.support := by
  rw [Perm.mem_support, Perm.mem_support, not_iff_not]
  refine ⟨fun h ↦ by rw [← expPerm_spec hp g hg τ u, h], fun h ↦ ?_⟩
  have hpow : g ^ (expPerm hp g hg τ u).val = g ^ u.val :=
    Units.ext (by simpa [expPerm_spec hp g hg τ u] using h)
  have hmod := pow_eq_pow_iff_modEq.mp hpow
  rw [hg, Nat.ModEq, Nat.mod_eq_of_lt (ZMod.val_lt _), Nat.mod_eq_of_lt (ZMod.val_lt _)] at hmod
  exact ZMod.val_injective (p - 1) hmod

private theorem expPerm_unitAut {p : ℕ} [NeZero p] [NeZero (p - 1)] (hp : Nat.Prime p)
    (g : (ZMod p)ˣ) (hg : orderOf g = p - 1) (c u : ZMod (p - 1)) :
    expPerm hp g hg ((addAutSubgroupZModEquivUnits p).symm (g ^ c.val)).1 u = u + c := by
  have hpow : g ^ (expPerm hp g hg
      ((addAutSubgroupZModEquivUnits p).symm (g ^ c.val)).1 u).val = g ^ (u + c).val := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, expPerm_spec,
      addAutSubgroupZModEquivUnits_symm_apply, Units.val_pow_eq_pow_val, ← pow_add, ZMod.val_add]
    have hord_eq : g ^ ((u.val + c.val) % (p - 1)) = g ^ (u.val + c.val) := by
      rw [congrArg (fun k ↦ (u.val + c.val) % k) hg.symm, pow_mod_orderOf]
    simpa [Units.val_pow_eq_pow_val] using (congrArg Units.val hord_eq).symm
  have hmod := pow_eq_pow_iff_modEq.mp hpow
  rw [hg, Nat.ModEq, Nat.mod_eq_of_lt (ZMod.val_lt _), Nat.mod_eq_of_lt (ZMod.val_lt _)] at hmod
  exact ZMod.val_injective (p - 1) hmod

/-- The least strictly positive residue modulo $m$ of $u \in \mathrm{ZMod}\,m$, sending $0$ to $m$
and nonzero residues to their values in $\{1, \ldots, m - 1\}$ (Section 6.3.2). -/
def posRes (m : ℕ) (u : ZMod m) : ℕ :=
  if u.val = 0 then m else u.val

theorem posRes_def (m : ℕ) (u : ZMod m) :
    posRes m u = if u.val = 0 then m else u.val := by rfl

private theorem posModSub_one_eq_posRes_sub_one {m : ℕ} (hm : 2 ≤ m) {v : ZMod m} (hv : v ≠ 1) :
    posModSub m v 1 = posRes m v - 1 := by
  have : NeZero m := ⟨by omega⟩
  have : Fact (1 < m) := ⟨by omega⟩
  rw [posModSub_eq_val_of_ne hv, posRes]
  by_cases hv0 : v.val = 0
  · have hvz : v = 0 := (ZMod.val_eq_zero v).mp hv0
    subst hvz
    simp only [ZMod.val_zero, ↓reduceIte, zero_sub]
    have hneg1 : (-1 : ZMod m).val = m - 1 := by
      rw [ZMod.neg_val]
      have h1 : (1 : ZMod m).val = 1 := ZMod.val_one m
      have hne : (1 : ZMod m) ≠ 0 := fun h ↦ by
        have := congrArg ZMod.val h; rw [h1, ZMod.val_zero] at this; omega
      simp [hne, h1]
    exact hneg1
  · simp only [hv0, ↓reduceIte]
    have h1val : (1 : ZMod m).val = 1 := ZMod.val_one m
    have hv_pos : 0 < v.val := Nat.pos_of_ne_zero hv0
    have hv_gt1 : 1 < v.val := by
      by_contra hle
      have hv1 : v.val = 1 := by omega
      exact hv (ZMod.val_injective m (hv1.trans h1val.symm))
    have hsub : (v - 1).val = v.val - 1 := by
      have hvlt : v.val < m := ZMod.val_lt v
      have hnat : ((v.val - 1 : ℕ) : ZMod m) = v - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ v.val), ZMod.natCast_zmod_val, Nat.cast_one]
      rw [← hnat, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    exact hsub

private theorem two_le_posRes_of_ne_one {m : ℕ} (hm : 2 ≤ m) {v : ZMod m} (hv : v ≠ 1) :
    2 ≤ posRes m v := by
  have : NeZero m := ⟨by omega⟩
  have : Fact (1 < m) := ⟨by omega⟩
  rw [posRes]
  split_ifs with h0
  · exact hm
  · have h1val : (1 : ZMod m).val = 1 := ZMod.val_one m
    have hv_pos : 0 < v.val := Nat.pos_of_ne_zero h0
    by_contra hlt
    have hv1 : v.val = 1 := by omega
    exact hv (ZMod.val_injective m (hv1.trans h1val.symm))

/-- Algorithm 6.4 canonical form for prime-order permutations on $C_p$ ($p$ prime): given a
primitive root $g \in (\mathrm{ZMod}\,p)^\times$ and a counterexample $\tau \in \mathrm{Sym}_0(C_p)$
of prime order $q < p$, there exist $\alpha \in \mathrm{Aut}_{\mathrm{gp}}(C_p)$ and $m \in
\mathbb{N}$ coprime to $q$ such that $\tau' = \alpha \tau^m \alpha^{-1}$ is a counterexample of
order $q$ moving $g = g^1 \in C_p$ whose exponent permutation $\lambda = \mathrm{expPerm}(g, \tau')$
satisfies the minimum-jump condition $\lambda(u) \ominus u \ge u_2 - 1$ (Equation (6.11)) on its
entire support and minimizes the second element $u_2 = \mathrm{posRes}(\lambda(1))$ of the cycle of
$u_1 = 1$ among all $u_{j+1} = \mathrm{posRes}(\lambda^j(1))$ for $1 \le j \le q - 1$
(Equation (6.12)). -/
theorem alg4_prime_order_canonical_form {p q : ℕ} [NeZero p] [NeZero (p - 1)]
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hqp : q < p) (g : (ZMod p)ˣ)
    (hg : orderOf g = p - 1) {τ : symo (ZMod p)} (hτce : IsCounterexample τ)
    (hτord : orderOf τ = q) :
    ∃ (α : addAutSubgroup (ZMod p)) (m : ℕ), Nat.Coprime m q ∧
      let τ' : symo (ZMod p) := α.1 * τ ^ m * α.1⁻¹
      let lam : Equiv.Perm (ZMod (p - 1)) := expPerm hp g hg τ'
      IsCounterexample τ' ∧
      orderOf τ' = q ∧
      (g : ZMod p) ∈ τ'.1.support ∧
      (∀ u ∈ lam.support,
        posRes (p - 1) (lam 1) - 1 ≤ posModSub (p - 1) (lam u) u) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ q - 1 →
        posRes (p - 1) (lam 1) ≤ posRes (p - 1) ((lam ^ j) 1)) := by
  have hm2 : 2 ≤ p - 1 := by have := hq.two_le; omega
  have : Fact (1 < p - 1) := ⟨by omega⟩
  have hcop_of_lt : ∀ m : ℕ, 1 ≤ m → m ≤ q - 1 → Nat.Coprime m q := fun m hm1 hmq ↦
    (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm
  let pairs : Finset (ℕ × ZMod (p - 1)) :=
    (Finset.Icc 1 (q - 1)).biUnion fun m ↦
      (expPerm hp g hg (τ ^ m)).support.map ⟨fun u ↦ (m, u), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  have hpairs_mem : ∀ (m : ℕ) (u : ZMod (p - 1)),
      (m, u) ∈ pairs ↔ (1 ≤ m ∧ m ≤ q - 1) ∧ u ∈ (expPerm hp g hg (τ ^ m)).support := by
    intro m u
    simp only [pairs, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_map]
    refine ⟨?_, fun ⟨hm, hu⟩ ↦ ⟨m, hm, u, hu, rfl⟩⟩
    rintro ⟨m', hm', u', hu', heq⟩
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    exact ⟨hm', hu'⟩
  have hpairs_ne : pairs.Nonempty := by
    have hτne1 : expPerm hp g hg (τ ^ 1) ≠ 1 := fun h1 ↦ by
      rw [pow_one] at h1
      have : τ = 1 := (expPerm hp g hg).injective (h1.trans (map_one _).symm)
      rw [this, orderOf_one] at hτord; exact hq.ne_one hτord.symm
    obtain ⟨u, hu⟩ : (expPerm hp g hg (τ ^ 1)).support.Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr fun hemp ↦ hτne1 (Perm.support_eq_empty_iff.mp hemp)
    exact ⟨(1, u), (hpairs_mem 1 u).mpr ⟨⟨le_rfl, by have := hq.two_le; omega⟩, hu⟩⟩
  obtain ⟨⟨m, u₀⟩, hmu₀_mem, hmu₀_min⟩ := Finset.exists_min_image pairs
    (fun pr ↦ posModSub (p - 1) (expPerm hp g hg (τ ^ pr.1) pr.2) pr.2) hpairs_ne
  obtain ⟨⟨hm1, hmq⟩, hu₀_supp⟩ := (hpairs_mem m u₀).mp hmu₀_mem
  have hm_cop : Nat.Coprime m q := hcop_of_lt m hm1 hmq
  let c : ZMod (p - 1) := 1 - u₀
  let α : addAutSubgroup (ZMod p) := (addAutSubgroupZModEquivUnits p).symm (g ^ c.val)
  let τ' : symo (ZMod p) := α.1 * τ ^ m * α.1⁻¹
  let lam : Equiv.Perm (ZMod (p - 1)) := expPerm hp g hg τ'
  have hα_exp : expPerm hp g hg α.1 = Equiv.addRight c := by
    ext x; exact expPerm_unitAut hp g hg c x
  have hconj_exp : ∀ (k : ℕ) (u : ZMod (p - 1)),
      expPerm hp g hg (α.1 * τ ^ k * α.1⁻¹) u = expPerm hp g hg (τ ^ k) (u - c) + c := fun k u ↦ by
    rw [map_mul, map_mul, map_inv, hα_exp]; simp [Perm.mul_apply, sub_eq_add_neg]
  have hlam_jump : ∀ u : ZMod (p - 1),
      posModSub (p - 1) (lam u) u =
        posModSub (p - 1) (expPerm hp g hg (τ ^ m) (u - c)) (u - c) := fun u ↦ by
    rw [show lam u = expPerm hp g hg (τ ^ m) (u - c) + c from hconj_exp m u]
    simpa [sub_add_cancel] using
      posModSub_add_right (p - 1) (expPerm hp g hg (τ ^ m) (u - c)) (u - c) c
  have h1_sub_c : (1 : ZMod (p - 1)) - c = u₀ := sub_sub_cancel 1 u₀
  have h1_supp_lam : (1 : ZMod (p - 1)) ∈ lam.support := Perm.mem_support.mpr fun hfix ↦ by
    have h1 := hconj_exp m 1
    rw [show expPerm hp g hg (α.1 * τ ^ m * α.1⁻¹) 1 = 1 from hfix, h1_sub_c] at h1
    exact Perm.mem_support.mp hu₀_supp
      (by simpa [h1_sub_c] using (congrArg (· - c) h1).symm)
  have hg_supp : (g : ZMod p) ∈ τ'.1.support := by
    have hval1 : (1 : ZMod (p - 1)).val = 1 := ZMod.val_one (p - 1)
    simpa [hval1] using (mem_support_expPerm_iff hp g hg τ' 1).mp h1_supp_lam
  have hτ'_ord : orderOf τ' = q := by
    have hconj_ord : orderOf (α.1 * τ ^ m * α.1⁻¹) = orderOf (τ ^ m) := by
      simpa [MulAut.conj_apply] using MulEquiv.orderOf_eq (MulAut.conj α.1) (τ ^ m)
    exact hconj_ord.trans ((orderOf_pow_eq_of_coprime (hτord.symm ▸ hm_cop)).trans hτord)
  have hlam_ord : orderOf lam = q := (MulEquiv.orderOf_eq (expPerm hp g hg) τ').trans hτ'_ord
  have hlam1_ne1 : lam 1 ≠ 1 := Perm.mem_support.mp h1_supp_lam
  have hmin_jump : ∀ u ∈ lam.support,
      posRes (p - 1) (lam 1) - 1 ≤ posModSub (p - 1) (lam u) u := fun u hu ↦ by
    rw [← posModSub_one_eq_posRes_sub_one hm2 hlam1_ne1, hlam_jump 1, h1_sub_c, hlam_jump u]
    have huc_supp : u - c ∈ (expPerm hp g hg (τ ^ m)).support := Perm.mem_support.mpr fun hfix ↦
      Perm.mem_support.mp hu (by rw [show lam u = _ from hconj_exp m u, hfix, sub_add_cancel])
    exact hmu₀_min (m, u - c) ((hpairs_mem m (u - c)).mpr ⟨⟨hm1, hmq⟩, huc_supp⟩)
  have hsec_min : ∀ j : ℕ, 1 ≤ j → j ≤ q - 1 →
      posRes (p - 1) (lam 1) ≤ posRes (p - 1) ((lam ^ j) 1) := fun j hj1 hjq ↦ by
    let m' : ℕ := (m * j) % q
    have hm'_cop : Nat.Coprime m' q := by
      rw [Nat.Coprime, ← Nat.gcd_rec q (m * j), Nat.gcd_comm]
      exact (hm_cop.mul_left (hcop_of_lt j hj1 hjq)).gcd_eq_one
    have hm'_pos : 1 ≤ m' := Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0] at hm'_cop; exact hq.ne_one ((Nat.coprime_zero_left _).mp hm'_cop)
    have hm'_le : m' ≤ q - 1 := by have := Nat.mod_lt (m * j) hq.pos; omega
    have hpow_m' : τ' ^ j = α.1 * τ ^ m' * α.1⁻¹ := by
      rw [show τ' ^ j = α.1 * (τ ^ m) ^ j * α.1⁻¹ by simp [τ', conj_pow],
        ← pow_mul, ← pow_mod_orderOf τ (m * j), hτord]
    have hlamj_apply : ∀ u : ZMod (p - 1),
        (lam ^ j) u = expPerm hp g hg (τ ^ m') (u - c) + c := fun u ↦ by
      change ((expPerm hp g hg τ') ^ j) u = _
      rw [← map_pow, hpow_m']; exact hconj_exp m' u
    have hlamj1_ne1 : (lam ^ j) 1 ≠ 1 := fun hfix ↦ by
      let cyc := lam.cycleOf 1
      have hcyc := (Perm.mem_cycleFactorsFinset_iff.mp
        (Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr h1_supp_lam)).1
      have hcyc1 : cyc 1 ≠ 1 := by rw [Perm.cycleOf_apply_self]; exact hlam1_ne1
      have hcyc_ord : orderOf cyc = q :=
        (hq.eq_one_or_self_of_dvd _ (hlam_ord ▸ orderOf_dvd_of_pow_eq_one
          ((hcyc.pow_eq_one_iff' hcyc1).mpr (by
            rw [Perm.cycleOf_pow_apply_self, pow_orderOf_eq_one]; rfl)))).resolve_left
          (by rw [hcyc.orderOf]; have := hcyc.two_le_card_support; omega)
      have hj_dvd : q ∣ j := hcyc_ord ▸ orderOf_dvd_of_pow_eq_one
        ((hcyc.pow_eq_one_iff' hcyc1).mpr (by rw [Perm.cycleOf_pow_apply_self]; exact hfix))
      have := Nat.le_of_dvd (by omega) hj_dvd; omega
    have hu₀_supp' : u₀ ∈ (expPerm hp g hg (τ ^ m')).support := Perm.mem_support.mpr fun hfix ↦
      hlamj1_ne1 (by rw [hlamj_apply 1, h1_sub_c, hfix, add_sub_cancel])
    have hle := hmu₀_min (m', u₀) ((hpairs_mem m' u₀).mpr ⟨⟨hm'_pos, hm'_le⟩, hu₀_supp'⟩)
    have hjump1 : posModSub (p - 1) (expPerm hp g hg (τ ^ m) u₀) u₀ =
        posRes (p - 1) (lam 1) - 1 := by
      rw [← h1_sub_c, ← hlam_jump 1, posModSub_one_eq_posRes_sub_one hm2 hlam1_ne1]
    have hjumpj : posModSub (p - 1) (expPerm hp g hg (τ ^ m') u₀) u₀ =
        posRes (p - 1) ((lam ^ j) 1) - 1 := by
      have h1 : posModSub (p - 1) ((lam ^ j) 1) 1 =
          posModSub (p - 1) (expPerm hp g hg (τ ^ m') u₀) u₀ := by
        rw [hlamj_apply 1, h1_sub_c]
        have hc1 : u₀ + c = 1 := add_sub_cancel u₀ 1
        simpa [hc1] using posModSub_add_right (p - 1) (expPerm hp g hg (τ ^ m') u₀) u₀ c
      rw [← h1, posModSub_one_eq_posRes_sub_one hm2 hlamj1_ne1]
    rw [hjump1, hjumpj] at hle
    have hge2 := two_le_posRes_of_ne_one hm2 hlam1_ne1
    have hge2j := two_le_posRes_of_ne_one hm2 hlamj1_ne1
    omega
  exact ⟨α, m, hm_cop,
    isCounterexample_conj_addAut (isCounterexample_pow_of_coprime hτce (hτord.symm ▸ hm_cop)) α,
    hτ'_ord, hg_supp, hmin_jump, hsec_min⟩

end Algorithm4

end Papers.arxiv_2609_20028
