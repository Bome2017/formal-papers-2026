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
public import Mathlib.GroupTheory.Perm.Centralizer
public import TauCeti.GroupTheory.Perm.WreathProduct.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cycle Structure of Magma Automorphisms and Cyclic Prime-Power Reductions

Formalization of Section 5 (Proposition 5.1, Lemma 5.2, Propositions 5.3, 5.5, 5.6, Corollary 5.7,
Proposition 5.8) of Nigel P. Byott and Edgar Jasko, *Magma Automorphisms and Quasi-Linear Cycle
Sets* (`arXiv:2609.20028`), using standard Lean axioms only.

Main results: `centralizer_mulEquiv_pi`, `cycleBlockSubgroup_mulEquiv_wreath`,
`card_cycleBlockSubgroup`, `cycleBlockSubgroup_eq_closure` (Prop. 5.1);
`exists_pow_eqOn_of_commute_cycle`, `commute_cycle_pow_of_unique_length`,
`not_support_tauTilde_eq_of_odd_card`; `card_support_le_of_large_prime_dvd_orderOf` (Lem. 5.2);
`socle_ne_bot_iff_minSubgroup_le`, `socle_ne_bot_iff_forall_minSubgroup`, `socle_mul_ne_bot`
(Prop. 5.3); `exists_pow_prime_order_or_isSpecial`, `exists_counterexample_pair_prime_or_isSpecial`,
`exists_counterexample_small_prime_or_isSpecial` (Props. 5.5–5.6, Cor. 5.7);
`isSpecial_prime_props` (Prop. 5.8).
-/

public section

namespace Papers.arxiv_2609_20028

open Equiv

/-! ### Section 5: Proposition 5.1 (Centralizer of a permutation in $\mathrm{Sym}(n)$) -/

section PermCentralizer

variable {n : ℕ}

private abbrev Cent (π : Perm (Fin n)) := Subgroup.centralizer ({π} : Set (Perm (Fin n)))
private abbrev BlockIdx (π : Perm (Fin n)) (i : ℕ) :=
  {c : π.cycleFactorsFinset // c.1.support.card = i}
private abbrev BlockWreath (π : Perm (Fin n)) (i : ℕ) :=
  TauCeti.WreathProduct (Multiplicative (ZMod i)) (BlockIdx π i)

private def permCongrMulEquiv {α β : Type*} (e : α ≃ β) : Perm α ≃* Perm β where
  toEquiv := Equiv.permCongr e
  map_mul' _ _ := Equiv.permCongr_mul e _ _

/-- The index type of $i$-cycles of $\pi \in \mathrm{Sym}(n)$: fixed points when $i = 1$, and
cycle factors of support cardinality $i$ when $i \neq 1$. -/
@[expose] def cycleBlockIdx (π : Equiv.Perm (Fin n)) (i : ℕ) : Type :=
  if i = 1 then Function.fixedPoints π
  else {c : π.cycleFactorsFinset // c.1.support.card = i}

instance instFintypeCycleBlockIdx (π : Equiv.Perm (Fin n)) (i : ℕ) :
    Fintype (cycleBlockIdx π i) := by unfold cycleBlockIdx; split_ifs <;> infer_instance

instance instDecidableEqCycleBlockIdx (π : Equiv.Perm (Fin n)) (i : ℕ) :
    DecidableEq (cycleBlockIdx π i) := by unfold cycleBlockIdx; split_ifs <;> infer_instance

/-- Equivalence identifying `cycleBlockIdx π 1` with `Function.fixedPoints π`. -/
def cycleBlockIdxOneEquiv (π : Equiv.Perm (Fin n)) :
    cycleBlockIdx π 1 ≃ Function.fixedPoints π := Equiv.cast (by simp [cycleBlockIdx])

/-- Equivalence identifying `cycleBlockIdx π i` (for `i ≠ 1`) with the $i$-cycles of $\pi$. -/
def cycleBlockIdxEquivOfNeOne (π : Equiv.Perm (Fin n)) {i : ℕ} (hi : i ≠ 1) :
    cycleBlockIdx π i ≃ {c : π.cycleFactorsFinset // c.1.support.card = i} :=
  Equiv.cast (by simp [cycleBlockIdx, hi])

/-- The number $m_i$ of $i$-cycles of $\pi \in \mathrm{Sym}(n)$, including fixed points for
$i = 1$. -/
def cycleMultiplicity (π : Equiv.Perm (Fin n)) (i : ℕ) : ℕ := Fintype.card (cycleBlockIdx π i)

theorem cycleMultiplicity_def (π : Equiv.Perm (Fin n)) (i : ℕ) :
    cycleMultiplicity π i = Fintype.card (cycleBlockIdx π i) := by rfl

/-- The subset of `Fin n` consisting of points belonging to $i$-cycles of $\pi$. -/
def cycleBlockDomain (π : Equiv.Perm (Fin n)) (i : ℕ) : Set (Fin n) :=
  if i = 1 then Function.fixedPoints π
  else {x : Fin n | ∃ c ∈ π.cycleFactorsFinset, c.support.card = i ∧ x ∈ c.support}

@[simp]
theorem mem_cycleBlockDomain_one (π : Equiv.Perm (Fin n)) {x : Fin n} :
    x ∈ cycleBlockDomain π 1 ↔ π x = x := by simp [cycleBlockDomain]; rfl

theorem mem_cycleBlockDomain_of_ne_one (π : Equiv.Perm (Fin n)) {i : ℕ} (hi : i ≠ 1) {x : Fin n} :
    x ∈ cycleBlockDomain π i ↔
      ∃ c ∈ π.cycleFactorsFinset, c.support.card = i ∧ x ∈ c.support := by
  simp [cycleBlockDomain, hi]

private theorem centralizer_mem_cycleBlockDomain_iff {π : Perm (Fin n)} (g : Cent π) (i : ℕ)
    (x : Fin n) : (g : Perm (Fin n)) x ∈ cycleBlockDomain π i ↔ x ∈ cycleBlockDomain π i := by
  have hcomm : (g : Perm (Fin n)) * π = π * (g : Perm (Fin n)) :=
    (Subgroup.mem_centralizer_iff.mp g.2 π rfl).symm
  by_cases hi : i = 1
  · subst hi; simp only [mem_cycleBlockDomain_one]
    have hx := DFunLike.congr_fun hcomm x; simp only [Perm.mul_apply] at hx
    exact ⟨fun h ↦ (g : Perm (Fin n)).injective (hx.trans h),
      fun h ↦ hx.symm.trans (congrArg (g : Perm (Fin n)) h)⟩
  · simp only [mem_cycleBlockDomain_of_ne_one π hi]
    have step : ∀ (k : Perm (Fin n)) (y : Fin n), k * π = π * k →
        (∃ c ∈ π.cycleFactorsFinset, c.support.card = i ∧ y ∈ c.support) →
        ∃ c ∈ π.cycleFactorsFinset, c.support.card = i ∧ k y ∈ c.support := by
      rintro k y hk ⟨c, hc, hcard, hy⟩
      refine ⟨k * c * k⁻¹, ?_, by rw [Perm.support_conj, Finset.card_map, hcard],
        by rw [Perm.support_conj, Finset.mem_map]; exact ⟨y, hy, rfl⟩⟩
      have hmem := (Perm.mem_cycleFactorsFinset_conj π k c).mpr hc
      rwa [show k * π * k⁻¹ = π by rw [hk, mul_inv_cancel_right]] at hmem
    refine ⟨fun h ↦ ?_, step (g : Perm (Fin n)) x hcomm⟩
    have hcomm' : (g : Perm (Fin n))⁻¹ * π = π * (g : Perm (Fin n))⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hcomm, mul_inv_cancel_right]
    simpa [Perm.inv_def, Equiv.symm_apply_apply] using
      step (g : Perm (Fin n))⁻¹ ((g : Perm (Fin n)) x) hcomm' h

private theorem apply_mem_cycleBlockDomain_iff (π : Perm (Fin n)) (i : ℕ) (x : Fin n) :
    π x ∈ cycleBlockDomain π i ↔ x ∈ cycleBlockDomain π i :=
  centralizer_mem_cycleBlockDomain_iff ⟨π, Subgroup.mem_centralizer_iff.mpr fun _ h ↦ by
    rw [Set.mem_singleton_iff.mp h]⟩ i x

/-- The subgroup $Z_i \le C_{\mathrm{Sym}(n)}(\pi)$ of centralizer elements fixing every point
outside the union of $i$-cycles of $\pi$. -/
def cycleBlockSubgroup (π : Equiv.Perm (Fin n)) (i : ℕ) :
    Subgroup (Subgroup.centralizer ({π} : Set (Equiv.Perm (Fin n)))) where
  carrier := {g | ∀ x : Fin n, x ∉ cycleBlockDomain π i → (g : Perm (Fin n)) x = x}
  one_mem' _ _ := rfl
  mul_mem' {g h} hg hh x hx := by
    change (g : Perm (Fin n)) ((h : Perm (Fin n)) x) = x; rw [hh x hx, hg x hx]
  inv_mem' {g} hg x hx := by
    have hnot : (g⁻¹ : Perm (Fin n)) x ∉ cycleBlockDomain π i := fun hmem ↦
      hx (by simpa using (centralizer_mem_cycleBlockDomain_iff g i _).mpr hmem)
    exact (hg _ hnot).symm.trans (by simp)

@[simp]
theorem mem_cycleBlockSubgroup_iff {π : Equiv.Perm (Fin n)} {i : ℕ}
    {g : Subgroup.centralizer ({π} : Set (Equiv.Perm (Fin n)))} :
    g ∈ cycleBlockSubgroup π i ↔
      ∀ x : Fin n, x ∉ cycleBlockDomain π i → (g : Equiv.Perm (Fin n)) x = x := Iff.rfl

private def cycleBlockOf (π : Perm (Fin n)) (x : Fin n) : Fin n :=
  if hx : π x = x then ⟨0, Nat.zero_lt_of_lt x.isLt⟩
  else ⟨(π.cycleOf x).support.card - 1, by
    have hle : (π.cycleOf x).support.card ≤ n := by
      simpa [Fintype.card_fin] using Finset.card_le_univ (π.cycleOf x).support
    have := Perm.two_le_card_support_cycleOf_iff.mpr hx; omega⟩

private theorem mem_cycleBlockDomain_cycleBlockOf (π : Perm (Fin n)) (x : Fin n) :
    x ∈ cycleBlockDomain π ((cycleBlockOf π x).1 + 1) := by
  unfold cycleBlockOf; split_ifs with hx
  · simpa using hx
  · have := Perm.two_le_card_support_cycleOf_iff.mpr hx
    rw [mem_cycleBlockDomain_of_ne_one π (by dsimp only; omega)]
    exact ⟨π.cycleOf x, Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr (Perm.mem_support.mpr hx),
      by dsimp only; omega, by rw [Perm.mem_support, Perm.cycleOf_apply_self]; exact hx⟩

private theorem cycleBlockOf_eq_iff (π : Perm (Fin n)) (x : Fin n) (i : Fin n) :
    cycleBlockOf π x = i ↔ x ∈ cycleBlockDomain π (i.1 + 1) := by
  refine ⟨fun h ↦ h ▸ mem_cycleBlockDomain_cycleBlockOf π x, fun hx ↦ Fin.ext ?_⟩
  unfold cycleBlockOf; split_ifs with hfix
  · by_contra hne
    rcases (mem_cycleBlockDomain_of_ne_one π (by dsimp only at hne; omega)).mp hx with ⟨c, hc, _, h⟩
    exact Perm.mem_support.mp (Perm.mem_cycleFactorsFinset_support_le hc h) hfix
  · by_cases hi : i.1 + 1 = 1
    · rw [hi, mem_cycleBlockDomain_one] at hx; exact absurd hx hfix
    · rcases (mem_cycleBlockDomain_of_ne_one π hi).mp hx with ⟨c, hc, hcard, hxc⟩
      have hceq := Perm.cycle_is_cycleOf hxc hc; subst hceq; dsimp only; omega

private theorem cycleBlockOf_centralizer_apply {π : Perm (Fin n)} (g : Cent π) (x : Fin n) :
    cycleBlockOf π ((g : Perm (Fin n)) x) = cycleBlockOf π x := by
  rw [cycleBlockOf_eq_iff, centralizer_mem_cycleBlockDomain_iff]
  exact mem_cycleBlockDomain_cycleBlockOf π x

private noncomputable def restrictToCycleBlock (π : Perm (Fin n)) (i : ℕ) (g : Cent π) :
    cycleBlockSubgroup π i := by
  classical
  let σ : Perm (Fin n) := Perm.ofSubtype
    ((g : Perm (Fin n)).subtypePerm fun x ↦ centralizer_mem_cycleBlockDomain_iff g i x)
  refine ⟨⟨σ, Subgroup.mem_centralizer_iff.mpr fun y hy ↦ by
    rw [Set.mem_singleton_iff.mp hy]; refine Perm.ext fun x ↦ ?_; simp only [Perm.mul_apply]
    by_cases hx : x ∈ cycleBlockDomain π i
    · have hπx := (apply_mem_cycleBlockDomain_iff π i x).mpr hx
      simpa [σ, Perm.ofSubtype_apply_of_mem, hx, hπx] using
        DFunLike.congr_fun (Subgroup.mem_centralizer_iff.mp g.2 π rfl) x
    · have hπx : π x ∉ cycleBlockDomain π i := fun h ↦
        hx ((apply_mem_cycleBlockDomain_iff π i x).mp h)
      simp [σ, Perm.ofSubtype_apply_of_not_mem, hx, hπx]⟩,
    fun _ hx ↦ Perm.ofSubtype_apply_of_not_mem _ hx⟩

private theorem restrictToCycleBlock_apply_of_mem (π : Perm (Fin n)) (i : ℕ) (g : Cent π)
    {x : Fin n} (hx : x ∈ cycleBlockDomain π i) :
    ((restrictToCycleBlock π i g : Cent π) : Perm (Fin n)) x = (g : Perm (Fin n)) x := by
  classical
  change Perm.ofSubtype _ x = _; rw [Perm.ofSubtype_apply_of_mem _ hx]; rfl

/-- Proposition 5.1 (direct product decomposition): the centralizer of $\pi \in \mathrm{Sym}(n)$
is canonically isomorphic to $\prod_{i=1}^n Z_i$. -/
noncomputable def centralizer_mulEquiv_pi (π : Equiv.Perm (Fin n)) :
    Subgroup.centralizer ({π} : Set (Equiv.Perm (Fin n))) ≃*
      ∀ i : Fin n, cycleBlockSubgroup π (i.1 + 1) where
  toFun g i := restrictToCycleBlock π (i.1 + 1) g
  invFun f :=
    ⟨{ toFun := fun x ↦ (f (cycleBlockOf π x)).1.1 x
       invFun := fun x ↦ (f (cycleBlockOf π x)).1.1.symm x
       left_inv := fun x ↦ by
         dsimp only; rw [cycleBlockOf_centralizer_apply (f (cycleBlockOf π x)).1]
         exact Equiv.symm_apply_apply _ x
       right_inv := fun x ↦ by
         dsimp only
         rw [show cycleBlockOf π ((f (cycleBlockOf π x)).1.1.symm x) = cycleBlockOf π x by
           simpa [Perm.inv_def] using
             cycleBlockOf_centralizer_apply ((f (cycleBlockOf π x)).1)⁻¹ x]
         exact Equiv.apply_symm_apply _ x },
      Subgroup.mem_centralizer_iff.mpr fun y hy ↦ by
        rw [Set.mem_singleton_iff.mp hy]; refine Perm.ext fun x ↦ ?_
        simp only [Perm.mul_apply, Equiv.coe_fn_mk]
        rw [cycleBlockOf_centralizer_apply ⟨π, Subgroup.mem_centralizer_iff.mpr fun _ h ↦ by
          rw [Set.mem_singleton_iff.mp h]⟩ x]
        exact DFunLike.congr_fun
          (Subgroup.mem_centralizer_iff.mp (f (cycleBlockOf π x)).1.2 π rfl) x⟩
  left_inv g := Subtype.ext <| Perm.ext fun x ↦
    restrictToCycleBlock_apply_of_mem π _ g (mem_cycleBlockDomain_cycleBlockOf π x)
  right_inv f := funext fun i ↦ Subtype.ext <| Subtype.ext <| Perm.ext fun x ↦ by
    by_cases hx : x ∈ cycleBlockDomain π (i.1 + 1)
    · rw [restrictToCycleBlock_apply_of_mem π _ _ hx]
      change (f (cycleBlockOf π x)).1.1 x = (f i).1.1 x; rw [(cycleBlockOf_eq_iff π x i).mpr hx]
    · rw [(restrictToCycleBlock π (i.1 + 1) _).2 x hx, (f i).2 x hx]
  map_mul' g h := funext fun i ↦ Subtype.ext <| Subtype.ext <| Perm.ext fun x ↦ by
    change (restrictToCycleBlock π (i.1 + 1) (g * h)).1.1 x =
      (restrictToCycleBlock π (i.1 + 1) g).1.1 ((restrictToCycleBlock π (i.1 + 1) h).1.1 x)
    by_cases hx : x ∈ cycleBlockDomain π (i.1 + 1)
    · rw [restrictToCycleBlock_apply_of_mem π _ (g * h) hx,
        restrictToCycleBlock_apply_of_mem π _ h hx, restrictToCycleBlock_apply_of_mem π _ g
          ((centralizer_mem_cycleBlockDomain_iff h (i.1 + 1) x).mpr hx)]; rfl
    · rw [(restrictToCycleBlock π (i.1 + 1) (g * h)).2 x hx,
        (restrictToCycleBlock π (i.1 + 1) h).2 x hx, (restrictToCycleBlock π (i.1 + 1) g).2 x hx]

private noncomputable def cycleBlockOneEquivPerm (π : Perm (Fin n)) :
    cycleBlockSubgroup π 1 ≃* Perm (Function.fixedPoints π) where
  toFun g := (g.1 : Perm (Fin n)).subtypePerm fun x ↦ by
    simpa only [Function.mem_fixedPoints_iff, ← mem_cycleBlockDomain_one] using
      centralizer_mem_cycleBlockDomain_iff g.1 1 x
  invFun σ :=
    ⟨⟨Perm.ofSubtype σ, Subgroup.mem_centralizer_iff.mpr fun y hy ↦ by
      rw [Set.mem_singleton_iff.mp hy]; refine Perm.ext fun x ↦ ?_; simp only [Perm.mul_apply]
      by_cases hx : x ∈ Function.fixedPoints π
      · have hmem : Perm.ofSubtype σ x ∈ Function.fixedPoints π := by
          rw [Perm.ofSubtype_apply_of_mem σ hx]; exact (σ ⟨x, hx⟩).2
        rw [Function.mem_fixedPoints_iff.mp hx, Function.mem_fixedPoints_iff.mp hmem]
      · rw [Perm.ofSubtype_apply_of_not_mem σ hx,
          Perm.ofSubtype_apply_of_not_mem σ fun h ↦ hx (π.injective h)]⟩,
      fun _ hx ↦ Perm.ofSubtype_apply_of_not_mem σ fun h ↦
        hx ((mem_cycleBlockDomain_one π).mpr h)⟩
  left_inv g := Subtype.ext <| Subtype.ext <| Perm.ext fun x ↦ by
    by_cases hx : x ∈ Function.fixedPoints π
    · change Perm.ofSubtype _ x = _; rw [Perm.ofSubtype_apply_of_mem _ hx]; rfl
    · change Perm.ofSubtype _ x = _; rw [Perm.ofSubtype_apply_of_not_mem _ hx]
      exact (g.2 x (fun h ↦ hx ((mem_cycleBlockDomain_one π).mp h))).symm
  right_inv σ := Perm.ext fun ⟨x, hx⟩ ↦ Subtype.ext (Perm.ofSubtype_apply_of_mem σ hx)
  map_mul' _ _ := Perm.ext fun _ ↦ rfl

private theorem mult_zmod_eq_pow_val {i : ℕ} [NeZero i] (k : Multiplicative (ZMod i)) :
    k = (Multiplicative.ofAdd (1 : ZMod i)) ^ (Multiplicative.toAdd k).val :=
  Multiplicative.toAdd.injective (by simp [nsmul_eq_mul])

private noncomputable def cycleBlockDomainEquiv (π : Perm (Fin n)) {i : ℕ} (hi : 2 ≤ i)
    (a : Perm.Basis π) : BlockIdx π i × Multiplicative (ZMod i) ≃ cycleBlockDomain π i := by
  have hi1 : i ≠ 1 := (by omega); have : NeZero i := ⟨by omega⟩
  refine Equiv.ofBijective (fun p ↦
    ⟨(p.1.1.1 ^ (Multiplicative.toAdd p.2).val) (a p.1.1),
      (mem_cycleBlockDomain_of_ne_one π hi1).mpr ⟨p.1.1.1, p.1.1.2, p.1.2, by
        rw [Perm.pow_apply_mem_support]; exact a.mem_support_self p.1.1⟩⟩) ⟨?_, ?_⟩
  · rintro ⟨⟨c₁, hc₁⟩, k₁⟩ ⟨⟨c₂, hc₂⟩, k₂⟩ heq
    have hval : (c₁.1 ^ (Multiplicative.toAdd k₁).val) (a c₁) =
        (c₂.1 ^ (Multiplicative.toAdd k₂).val) (a c₂) := congrArg Subtype.val heq
    have hm1 : (c₁.1 ^ (Multiplicative.toAdd k₁).val) (a c₁) ∈ c₁.1.support := by
      rw [Perm.pow_apply_mem_support]; exact a.mem_support_self c₁
    have hm2 : (c₁.1 ^ (Multiplicative.toAdd k₁).val) (a c₁) ∈ c₂.1.support := by
      rw [hval, Perm.pow_apply_mem_support]; exact a.mem_support_self c₂
    have hc_eq : c₁ = c₂ := Subtype.ext
      ((Perm.cycle_is_cycleOf hm1 c₁.2).trans (Perm.cycle_is_cycleOf hm2 c₂.2).symm)
    subst hc_eq; have hcyc := (Perm.mem_cycleFactorsFinset_iff.mp c₁.2).1
    have hmod := pow_eq_pow_iff_modEq.mp (hcyc.pow_eq_pow_iff.mpr
      ⟨a c₁, Perm.mem_support.mp (a.mem_support_self c₁), hval⟩)
    rw [hcyc.orderOf, hc₁, Nat.ModEq, Nat.mod_eq_of_lt (ZMod.val_lt _),
      Nat.mod_eq_of_lt (ZMod.val_lt _)] at hmod
    have hk : k₁ = k₂ := Multiplicative.toAdd.injective (ZMod.val_injective i hmod); subst hk; rfl
  · rintro ⟨x, hx⟩
    rcases (mem_cycleBlockDomain_of_ne_one π hi1).mp hx with ⟨c, hc, hcard, hxc⟩
    let c' : π.cycleFactorsFinset := ⟨c, hc⟩; have hcyc := (Perm.mem_cycleFactorsFinset_iff.mp hc).1
    obtain ⟨m, hm_lt, hm_eq⟩ := (hcyc.sameCycle (Perm.mem_support.mp (a.mem_support_self c'))
      (Perm.mem_support.mp hxc)).exists_pow_eq_of_mem_support (a.mem_support_self c')
    rw [hcyc.cycleOf_eq (Perm.mem_support.mp (a.mem_support_self c')), hcard] at hm_lt
    refine ⟨(⟨c', hcard⟩, Multiplicative.ofAdd (m : ZMod i)), Subtype.ext ?_⟩
    change (c ^ (m : ZMod i).val) (a c') = x; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hm_lt, hm_eq]

private theorem cycleBlockDomainEquiv_pi_apply (π : Perm (Fin n)) {i : ℕ} (hi : 2 ≤ i)
    (a : Perm.Basis π) (c : BlockIdx π i) (k : Multiplicative (ZMod i)) :
    π (cycleBlockDomainEquiv π hi a (c, k)).1 =
      (cycleBlockDomainEquiv π hi a (c, Multiplicative.ofAdd (1 : ZMod i) * k)).1 := by
  have : NeZero i := ⟨by omega⟩; have : Fact (1 < i) := ⟨by omega⟩
  change π ((c.1.1 ^ (Multiplicative.toAdd k).val) (a c.1)) =
    (c.1.1 ^ (Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod i) * k)).val) (a c.1)
  have hmem : (c.1.1 ^ (Multiplicative.toAdd k).val) (a c.1) ∈ c.1.1.support := by
    rw [Perm.pow_apply_mem_support]; exact a.mem_support_self c.1
  rw [((Perm.mem_cycleFactorsFinset_iff.mp c.1.2).2 _ hmem).symm]
  have hord : orderOf c.1.1 = i := (Perm.mem_cycleFactorsFinset_iff.mp c.1.2).1.orderOf.trans c.2
  rw [show (Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod i) * k)).val =
      (1 + (Multiplicative.toAdd k).val) % i by simp [ZMod.val_add, ZMod.val_one],
    ← Perm.mul_apply, ← pow_succ', add_comm 1,
    congrArg (((Multiplicative.toAdd k).val + 1) % ·) hord.symm, pow_mod_orderOf, add_comm]

private noncomputable def wreathBaseHom (π : Perm (Fin n)) {i : ℕ} (hi : 2 ≤ i) (a : Perm.Basis π) :
    BlockWreath π i →* Perm (Fin n) := by
  classical
  exact Perm.ofSubtype.comp ((permCongrMulEquiv (cycleBlockDomainEquiv π hi a)).toMonoidHom.comp
    (TauCeti.WreathProduct.imprimitiveToPerm (Multiplicative (ZMod i))
      (BlockIdx π i) (Multiplicative (ZMod i))))

private theorem wreathBaseHom_apply_of_mem (π : Perm (Fin n)) {i : ℕ} (hi : 2 ≤ i)
    (a : Perm.Basis π) (w : BlockWreath π i) (c : BlockIdx π i) (k : Multiplicative (ZMod i)) :
    wreathBaseHom π hi a w (cycleBlockDomainEquiv π hi a (c, k)).1 =
      (cycleBlockDomainEquiv π hi a (w.right c, w.left (w.right c) * k)).1 := by
  classical
  change Perm.ofSubtype _ _ = _
  rw [Perm.ofSubtype_apply_of_mem _ (cycleBlockDomainEquiv π hi a (c, k)).2]
  simp only [permCongrMulEquiv, MulEquiv.coe_toMonoidHom, MonoidHom.comp_apply, MulEquiv.coe_mk,
    Equiv.permCongr_apply, Subtype.coe_eta, Equiv.symm_apply_apply]
  rw [TauCeti.WreathProduct.imprimitiveToPerm_apply]; rfl

private theorem wreathBaseHom_apply_of_not_mem (π : Perm (Fin n)) {i : ℕ} (hi : 2 ≤ i)
    (a : Perm.Basis π) (w : BlockWreath π i) {x : Fin n} (hx : x ∉ cycleBlockDomain π i) :
    wreathBaseHom π hi a w x = x := by
  classical
  exact Perm.ofSubtype_apply_of_not_mem _ hx

private noncomputable def wreathToCycleBlockHom (π : Perm (Fin n)) {i : ℕ} (hi : 2 ≤ i)
    (a : Perm.Basis π) : BlockWreath π i →* cycleBlockSubgroup π i where
  toFun w :=
    ⟨⟨wreathBaseHom π hi a w, Subgroup.mem_centralizer_iff.mpr fun y hy ↦ by
      rw [Set.mem_singleton_iff.mp hy]; refine Perm.ext fun x ↦ ?_; simp only [Perm.mul_apply]
      by_cases hx : x ∈ cycleBlockDomain π i
      · obtain ⟨⟨c, k⟩, hck⟩ := (cycleBlockDomainEquiv π hi a).surjective ⟨x, hx⟩
        have hx_eq : x = (cycleBlockDomainEquiv π hi a (c, k)).1 := (congrArg Subtype.val hck).symm
        rw [hx_eq, cycleBlockDomainEquiv_pi_apply, wreathBaseHom_apply_of_mem,
          wreathBaseHom_apply_of_mem, cycleBlockDomainEquiv_pi_apply]; congr 2; rw [mul_left_comm]
      · rw [wreathBaseHom_apply_of_not_mem π hi a w hx,
          wreathBaseHom_apply_of_not_mem π hi a w fun h ↦
            hx ((apply_mem_cycleBlockDomain_iff π i x).mp h)]⟩,
      fun _ hx ↦ wreathBaseHom_apply_of_not_mem π hi a w hx⟩
  map_one' := Subtype.ext <| Subtype.ext (map_one (wreathBaseHom π hi a))
  map_mul' w₁ w₂ := Subtype.ext <| Subtype.ext (map_mul (wreathBaseHom π hi a) w₁ w₂)

private theorem wreathToCycleBlockHom_bijective (π : Perm (Fin n)) {i : ℕ} (hi : 2 ≤ i)
    (a : Perm.Basis π) : Function.Bijective (wreathToCycleBlockHom π hi a) := by
  have : NeZero i := ⟨by omega⟩
  let e := cycleBlockDomainEquiv π hi a; let I := BlockIdx π i; let D := Multiplicative (ZMod i)
  refine ⟨fun w₁ w₂ h ↦ TauCeti.WreathProduct.imprimitiveToPerm_injective D I D
    (Perm.ext fun ⟨c, k⟩ ↦ ?_), fun g ↦ ?_⟩
  · have hx : wreathBaseHom π hi a w₁ (e (c, k)).1 = wreathBaseHom π hi a w₂ (e (c, k)).1 :=
      congrArg (fun g : cycleBlockSubgroup π i ↦ (g.1 : Perm (Fin n)) (e (c, k)).1) h
    rw [wreathBaseHom_apply_of_mem, wreathBaseHom_apply_of_mem] at hx
    simpa [TauCeti.WreathProduct.imprimitiveToPerm_apply] using e.injective (Subtype.ext hx)
  · let gSub : Perm (cycleBlockDomain π i) :=
      (g.1 : Perm (Fin n)).subtypePerm fun x ↦ centralizer_mem_cycleBlockDomain_iff g.1 i x
    let g' : Perm (I × D) := permCongrMulEquiv e.symm gSub
    let gen : D := Multiplicative.ofAdd (1 : ZMod i)
    have hg'_val : ∀ p, (e (g' p)).1 = (g.1 : Perm (Fin n)) (e p).1 := fun p ↦ by
      simp [g', gSub, permCongrMulEquiv, Equiv.permCongr_apply]
    have hg'_shift : ∀ c k, g' (c, gen * k) = ((g' (c, k)).1, gen * (g' (c, k)).2) := fun c k ↦ by
      apply e.injective; apply Subtype.ext
      rw [hg'_val, ← cycleBlockDomainEquiv_pi_apply π hi a c k, ← Perm.mul_apply,
        ← Subgroup.mem_centralizer_iff.mp g.1.2 π rfl, Perm.mul_apply, ← hg'_val]
      exact cycleBlockDomainEquiv_pi_apply π hi a (g' (c, k)).1 (g' (c, k)).2
    have hshift : ∀ (f : Perm (I × D)),
        (∀ c k, f (c, gen * k) = ((f (c, k)).1, gen * (f (c, k)).2)) →
        ∀ c k, f (c, k) = ((f (c, 1)).1, k * (f (c, 1)).2) := fun f hf c k ↦ by
      rw [mult_zmod_eq_pow_val k]
      induction (Multiplicative.toAdd k).val with
      | zero => simp
      | succ m ih => rw [pow_succ', hf, ih, mul_assoc]
    have hg'_all := hshift g' hg'_shift
    have hg'inv_all := hshift g'.symm fun c k ↦
      g'.injective (by rw [Equiv.apply_symm_apply, hg'_shift, Equiv.apply_symm_apply])
    let τ : Perm I :=
      { toFun := fun c ↦ (g' (c, 1)).1, invFun := fun c ↦ (g'.symm (c, 1)).1
        left_inv := fun c ↦ by
          have h := congrArg Prod.fst (Equiv.symm_apply_apply g' (c, (1 : D)))
          rwa [hg'inv_all] at h
        right_inv := fun c ↦ by
          have h := congrArg Prod.fst (Equiv.apply_symm_apply g' (c, (1 : D)))
          rwa [hg'_all] at h }
    let w : TauCeti.WreathProduct D I := SemidirectProduct.mk (fun d ↦ (g' (τ.symm d, 1)).2) τ
    refine ⟨w, Subtype.ext <| Subtype.ext <| Perm.ext fun x ↦ ?_⟩
    by_cases hx : x ∈ cycleBlockDomain π i
    · obtain ⟨⟨c, k⟩, hck⟩ := e.surjective ⟨x, hx⟩
      have hx_eq : x = (e (c, k)).1 := (congrArg Subtype.val hck).symm; rw [hx_eq]
      change wreathBaseHom π hi a w (e (c, k)).1 = (g.1 : Perm (Fin n)) (e (c, k)).1
      rw [wreathBaseHom_apply_of_mem, ← hg'_val,
        show (w.right c, w.left (w.right c) * k) = g' (c, k) by
          rw [hg'_all c k]; simp only [w, Equiv.symm_apply_apply]; rw [mul_comm]; rfl]
    · rw [(wreathToCycleBlockHom π hi a w).2 x hx, g.2 x hx]

/-- Proposition 5.1 (wreath-product structure): for every $i \ge 1$, the block centralizer $Z_i$ is
isomorphic to the wreath product $C_i \wr \mathrm{Sym}(m_i)$. -/
noncomputable def cycleBlockSubgroup_mulEquiv_wreath (π : Equiv.Perm (Fin n)) (i : ℕ)
    (hi : 1 ≤ i) :
    cycleBlockSubgroup π i ≃*
      TauCeti.WreathProduct (Multiplicative (ZMod i)) (cycleBlockIdx π i) := by
  by_cases hi1 : i = 1
  · subst hi1
    exact (cycleBlockOneEquivPerm π).trans ((TauCeti.WreathProduct.subsingletonBaseEquiv.symm).trans
      (TauCeti.WreathProduct.congr (cycleBlockIdxOneEquiv π).symm))
  · have hi2 : 2 ≤ i := by omega
    exact (MulEquiv.ofBijective (wreathToCycleBlockHom π hi2
        (Classical.choice (Perm.Basis.nonempty π)))
      (wreathToCycleBlockHom_bijective π hi2 _)).symm.trans
      (TauCeti.WreathProduct.congr (cycleBlockIdxEquivOfNeOne π hi1).symm)

/-- Proposition 5.1 (cardinality): for every $i \ge 1$, $|Z_i| = i^{m_i} m_i!$. -/
theorem card_cycleBlockSubgroup (π : Equiv.Perm (Fin n)) (i : ℕ) (hi : 1 ≤ i) :
    Nat.card (cycleBlockSubgroup π i) =
      i ^ (cycleMultiplicity π i) * (cycleMultiplicity π i).factorial := by
  have : NeZero i := ⟨by omega⟩
  rw [Nat.card_congr (cycleBlockSubgroup_mulEquiv_wreath π i hi).toEquiv,
    TauCeti.WreathProduct.card]
  simp only [cycleMultiplicity, Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]

/-- The set of $i$-cycles of $\pi$ viewed inside $C_{\mathrm{Sym}(n)}(\pi)$. -/
def cycleBlockCycles (π : Equiv.Perm (Fin n)) (i : ℕ) :
    Set (Subgroup.centralizer ({π} : Set (Equiv.Perm (Fin n)))) :=
  {g | ∃ c ∈ π.cycleFactorsFinset, c.support.card = i ∧ (g : Perm (Fin n)) = c}

private def liftCycleBlockPerm (π : Perm (Fin n)) (i : ℕ) :
    Perm (BlockIdx π i) →* Perm.OnCycleFactors.range_toPermHom' π where
  toFun σ := ⟨Perm.ofSubtype σ, Perm.OnCycleFactors.mem_range_toPermHom'_iff.mpr fun c ↦
    by by_cases hc : c.1.support.card = i
       · rw [Perm.ofSubtype_apply_of_mem σ hc]; exact (σ ⟨c, hc⟩).2.trans hc.symm
       · rw [Perm.ofSubtype_apply_of_not_mem σ hc]⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

/-- The canonical embedding of $\mathrm{Sym}(m_i)$ into $C_{\mathrm{Sym}(n)}(\pi)$ permuting the
$i$-cycles of $\pi$ via a basis $a$ (or permuting fixed points when $i = 1$). -/
noncomputable def cycleBlockSymHom (π : Equiv.Perm (Fin n)) (i : ℕ) (a : Equiv.Perm.Basis π) :
    Equiv.Perm (cycleBlockIdx π i) →* Subgroup.centralizer ({π} : Set (Equiv.Perm (Fin n))) :=
  if hi1 : i = 1 then
    (cycleBlockSubgroup π 1).subtype.comp
      ((cycleBlockOneEquivPerm π).symm.toMonoidHom.comp
        (permCongrMulEquiv (by subst hi1; exact cycleBlockIdxOneEquiv π)).toMonoidHom)
  else
    a.toCentralizer.comp ((liftCycleBlockPerm π i).comp
      (permCongrMulEquiv (cycleBlockIdxEquivOfNeOne π hi1)).toMonoidHom)

/-- The symmetric group $\mathrm{Sym}(m_i)$ embeds injectively into $C_{\mathrm{Sym}(n)}(\pi)$
via `cycleBlockSymHom`. -/
theorem cycleBlockSymHom_injective (π : Equiv.Perm (Fin n)) (i : ℕ) (a : Equiv.Perm.Basis π) :
    Function.Injective (cycleBlockSymHom π i a) := by
  unfold cycleBlockSymHom; split_ifs with hi1
  · subst hi1
    exact (Subgroup.subtype_injective _).comp
      ((cycleBlockOneEquivPerm π).symm.injective.comp (permCongrMulEquiv _).injective)
  · intro σ₁ σ₂ h
    have h' := congrArg (Perm.OnCycleFactors.toPermHom π) h
    simp only [MonoidHom.comp_apply, Perm.Basis.toPermHom_apply_toCentralizer,
      liftCycleBlockPerm, MonoidHom.coe_mk, OneHom.coe_mk] at h'
    exact (permCongrMulEquiv _).injective (Perm.ofSubtype_injective h')

/-- Proposition 5.1 (generators): for every $i \ge 1$ and basis $a$ of $\pi$, $Z_i$ is generated by
the $i$-cycles of $\pi$ and the subgroup isomorphic to $\mathrm{Sym}(m_i)$ permuting those
$i$-cycles. -/
theorem cycleBlockSubgroup_eq_closure (π : Equiv.Perm (Fin n)) (i : ℕ) (hi : 1 ≤ i)
    (a : Equiv.Perm.Basis π) :
    cycleBlockSubgroup π i =
      Subgroup.closure (cycleBlockCycles π i ∪
        ((cycleBlockSymHom π i a).range :
          Set (Subgroup.centralizer ({π} : Set (Equiv.Perm (Fin n)))))) := by
  classical
  by_cases hi1 : i = 1
  · subst hi1
    have hcyc : cycleBlockCycles π 1 = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨c, hc, h, _⟩ ↦
      by have := (Perm.mem_cycleFactorsFinset_iff.mp hc).1.two_le_card_support; omega
    rw [hcyc, Set.empty_union, Subgroup.closure_eq]; ext g; simp only [MonoidHom.mem_range]
    exact ⟨fun hg ↦ ⟨(permCongrMulEquiv (cycleBlockIdxOneEquiv π)).symm
      (cycleBlockOneEquivPerm π ⟨g, hg⟩), by simp [cycleBlockSymHom]⟩,
      fun ⟨_, hσ⟩ ↦ by subst hσ; simp [cycleBlockSymHom]⟩
  · have hi2 : 2 ≤ i := (by omega); have : NeZero i := ⟨by omega⟩
    let I := BlockIdx π i; let φ := wreathToCycleBlockHom π hi2 a
    have hmem_supp : ∀ (c : I) (k : Multiplicative (ZMod i)),
        (cycleBlockDomainEquiv π hi2 a (c, k)).1 ∈ c.1.1.support := fun c k ↦ by
      change (c.1.1 ^ (Multiplicative.toAdd k).val) (a c.1) ∈ _
      rw [Perm.pow_apply_mem_support]; exact a.mem_support_self c.1
    have hφ_inl : ∀ c : I, ((φ (SemidirectProduct.inl (Pi.mulSingle c
        (Multiplicative.ofAdd (1 : ZMod i)))) : Cent π) : Perm (Fin n)) = c.1.1 := by
      intro c; refine Perm.ext fun x ↦ ?_; change wreathBaseHom π hi2 a _ x = c.1.1 x
      by_cases hx : x ∈ cycleBlockDomain π i
      · obtain ⟨⟨c', k⟩, hck⟩ := (cycleBlockDomainEquiv π hi2 a).surjective ⟨x, hx⟩
        have hx_eq : x = (cycleBlockDomainEquiv π hi2 a (c', k)).1 :=
          (congrArg Subtype.val hck).symm
        have hx_c' : x ∈ c'.1.1.support := hx_eq ▸ hmem_supp c' k
        rw [hx_eq, wreathBaseHom_apply_of_mem]
        simp only [SemidirectProduct.right_inl, SemidirectProduct.left_inl, Perm.coe_one, id_eq]
        by_cases hcc : c' = c
        · subst hcc; simp only [Pi.mulSingle_eq_same]
          rw [← cycleBlockDomainEquiv_pi_apply π hi2 a c' k, ← hx_eq]
          exact ((Perm.mem_cycleFactorsFinset_iff.mp c'.1.2).2 x hx_c').symm
        · simp only [Pi.mulSingle_eq_of_ne hcc, one_mul, ← hx_eq]
          have hdisj := Perm.disjoint_iff_disjoint_support.mp
            (Perm.cycleFactorsFinset_pairwise_disjoint π c.1.2 c'.1.2
              fun h ↦ hcc (Subtype.ext (Subtype.ext h.symm)))
          exact (Perm.notMem_support.mp (Finset.disjoint_right.mp hdisj hx_c')).symm
      · rw [wreathBaseHom_apply_of_not_mem π hi2 a _ hx]
        exact (Perm.notMem_support.mp fun hmem ↦
          hx ((mem_cycleBlockDomain_of_ne_one π hi1).mpr ⟨c.1.1, c.1.2, c.2, hmem⟩)).symm
    have hφ_inr : ∀ τ : Perm I, (φ (SemidirectProduct.inr τ) : Cent π) =
        cycleBlockSymHom π i a ((permCongrMulEquiv (cycleBlockIdxEquivOfNeOne π hi1)).symm τ) := by
      intro τ; refine Subtype.ext <| Perm.ext fun x ↦ ?_
      change wreathBaseHom π hi2 a (SemidirectProduct.inr τ) x = _
      rw [show (cycleBlockSymHom π i a
          ((permCongrMulEquiv (cycleBlockIdxEquivOfNeOne π hi1)).symm τ) : Perm (Fin n)) x =
          a.ofPermHomFun (liftCycleBlockPerm π i τ) x by
        simp [cycleBlockSymHom, hi1, Perm.Basis.toCentralizer_apply]]
      by_cases hx : x ∈ cycleBlockDomain π i
      · obtain ⟨⟨c, k⟩, hck⟩ := (cycleBlockDomainEquiv π hi2 a).surjective ⟨x, hx⟩
        have hx_eq : x = (cycleBlockDomainEquiv π hi2 a (c, k)).1 := (congrArg Subtype.val hck).symm
        have hpow_pi : ∀ (d : π.cycleFactorsFinset) (m : ℕ), (π ^ m) (a d) = (d.1 ^ m) (a d) := by
          intro d m; induction m with
          | zero => rfl
          | succ m ih =>
            rw [pow_succ', Perm.mul_apply, ih, pow_succ', Perm.mul_apply]
            exact ((Perm.mem_cycleFactorsFinset_iff.mp d.2).2 _ (by
              rw [Perm.pow_apply_mem_support]; exact a.mem_support_self d)).symm
        have hm : (π ^ ((Multiplicative.toAdd k).val : ℤ)) (a c.1) = x := by
          rw [zpow_natCast, hpow_pi, hx_eq]; rfl
        rw [a.ofPermHomFun_apply_of_cycleOf_mem _ (hx_eq ▸ hmem_supp c k) hm, hx_eq,
          wreathBaseHom_apply_of_mem]
        simp only [SemidirectProduct.right_inr, SemidirectProduct.left_inr, Pi.one_apply, one_mul,
          liftCycleBlockPerm, MonoidHom.coe_mk, OneHom.coe_mk,
          Perm.ofSubtype_apply_of_mem τ c.2, zpow_natCast, hpow_pi]; rfl
      · rw [wreathBaseHom_apply_of_not_mem π hi2 a _ hx]
        rcases a.mem_fixedPoints_or_exists_zpow_eq x with hfix | ⟨c, hxc, m, hm⟩
        · exact (a.ofPermHomFun_apply_of_mem_fixedPoints _ hfix).symm
        · have hne : c.1.support.card ≠ i := fun hcard ↦
            hx ((mem_cycleBlockDomain_of_ne_one π hi1).mpr ⟨c.1, c.2, hcard, hxc⟩)
          rw [a.ofPermHomFun_apply_of_cycleOf_mem _ hxc hm]
          simp only [liftCycleBlockPerm, MonoidHom.coe_mk, OneHom.coe_mk,
            Perm.ofSubtype_apply_of_not_mem τ hne, hm]
    refine le_antisymm (fun g hg ↦ ?_) (by
      rw [Subgroup.closure_le, Set.union_subset_iff]
      refine ⟨fun _ ⟨c, hc, hcard, hg⟩ _ hx ↦ hg ▸ Perm.notMem_support.mp fun hmem ↦
        hx ((mem_cycleBlockDomain_of_ne_one π hi1).mpr ⟨c, hc, hcard, hmem⟩),
        fun _ ⟨σ, hσ⟩ ↦ by
          subst hσ; have h := hφ_inr (permCongrMulEquiv (cycleBlockIdxEquivOfNeOne π hi1) σ)
          simp only [MulEquiv.symm_apply_apply] at h; rw [← h]; exact (φ _).2⟩)
    obtain ⟨w, hw⟩ := (wreathToCycleBlockHom_bijective π hi2 a).2 ⟨g, hg⟩
    rw [show g = (φ w : Cent π) from congrArg Subtype.val hw.symm,
      ← SemidirectProduct.inl_left_mul_inr_right w, map_mul]
    refine Subgroup.mul_mem _ ?_ (Subgroup.subset_closure (Or.inr (by rw [hφ_inr]; exact ⟨_, rfl⟩)))
    rw [show w.left = ∏ c : I, Pi.mulSingle c (w.left c) by
      ext c; simp [Finset.prod_apply, Pi.mulSingle_apply]]
    induction (Finset.univ : Finset I) using Finset.induction_on with
    | empty => simp
    | insert c s hcs ih =>
      rw [Finset.prod_insert hcs, map_mul, map_mul]; refine Subgroup.mul_mem _ ?_ ih
      rw [mult_zmod_eq_pow_val (w.left c), Pi.mulSingle_pow, map_pow, map_pow]
      exact Subgroup.pow_mem _ (Subgroup.subset_closure (Or.inl ⟨c.1.1, c.1.2, c.2, hφ_inl c⟩)) _

end PermCentralizer

/-! ### Reusable cycle-commutation and odd-support helpers -/

section CycleHelpers

/-- If $\sigma$ commutes with a cycle $\zeta$, then $\sigma$ agrees with a power $\zeta^a$
($a < |\mathrm{Supp}(\zeta)|$) on $\mathrm{Supp}(\zeta)$. -/
theorem exists_pow_eqOn_of_commute_cycle {α : Type*} [Fintype α] [DecidableEq α]
    {σ ζ : Equiv.Perm α} (hζ : ζ.IsCycle) (hcomm : Commute σ ζ) :
    ∃ a : ℕ, a < ζ.support.card ∧ ∀ x ∈ ζ.support, σ x = (ζ ^ a) x := by
  obtain ⟨x₀, hx₀⟩ := hζ.nonempty_support
  have hσx₀ : σ x₀ ∈ ζ.support := Perm.mem_support.mpr fun hfix ↦
    Perm.mem_support.mp hx₀ (σ.injective ((DFunLike.congr_fun hcomm x₀).trans hfix))
  obtain ⟨a, ha_lt, ha_eq⟩ := (hζ.sameCycle (Perm.mem_support.mp hx₀)
    (Perm.mem_support.mp hσx₀)).exists_pow_eq_of_mem_support hx₀
  rw [hζ.cycleOf_eq (Perm.mem_support.mp hx₀)] at ha_lt
  refine ⟨a, ha_lt, fun x hx ↦ ?_⟩
  obtain ⟨m, _, rfl⟩ := (hζ.sameCycle (Perm.mem_support.mp hx₀)
    (Perm.mem_support.mp hx)).exists_pow_eq_of_mem_support hx₀
  have h1 := DFunLike.congr_fun (hcomm.pow_right m) x₀; simp only [Perm.mul_apply] at h1
  rw [h1, ← ha_eq, ← Perm.mul_apply, ← pow_add, add_comm, pow_add, Perm.mul_apply]

/-- If $\sigma$ commutes with $\pi$ and $\zeta \in \pi.\mathrm{cycleFactorsFinset}$ is the unique
cycle of $\pi$ of its length, then $\sigma$ restricts to a power of $\zeta$ on
$\mathrm{Supp}(\zeta)$. -/
theorem commute_cycle_pow_of_unique_length {α : Type*} [Fintype α] [DecidableEq α]
    {σ π ζ : Equiv.Perm α} (hcomm : Commute σ π) (hζ : ζ ∈ π.cycleFactorsFinset)
    (huniq : ∀ c ∈ π.cycleFactorsFinset, c.support.card = ζ.support.card → c = ζ) :
    ∃ a : ℕ, a < ζ.support.card ∧ ∀ x ∈ ζ.support, σ x = (ζ ^ a) x := by
  have hconj_mem : σ * ζ * σ⁻¹ ∈ π.cycleFactorsFinset := by
    have h := (Perm.mem_cycleFactorsFinset_conj π σ ζ).mpr hζ
    rwa [show σ * π * σ⁻¹ = π by rw [hcomm.eq, mul_inv_cancel_right]] at h
  exact exists_pow_eqOn_of_commute_cycle (Perm.mem_cycleFactorsFinset_iff.mp hζ).1
    (mul_inv_eq_iff_eq_mul.mp (huniq _ hconj_mem (by rw [Perm.support_conj, Finset.card_map])))

private theorem exists_mem_cycleFactors_dvd_of_prime_dvd_orderOf {α : Type*} [Fintype α]
    [DecidableEq α] {π : Perm α} {q : ℕ} (hq : Nat.Prime q) (hdvd : q ∣ orderOf π) :
    ∃ c ∈ π.cycleFactorsFinset, q ∣ c.support.card := by
  rw [← Perm.lcm_cycleType] at hdvd
  have hmem : ∀ s : Multiset ℕ, q ∣ s.lcm → ∃ l ∈ s, q ∣ l := fun s ↦ by
    induction s using Multiset.induction_on with
    | empty => intro h1; simp only [Multiset.lcm_zero] at h1
               exact absurd (Nat.le_of_dvd Nat.one_pos h1) (by have := hq.two_le; omega)
    | cons a s ih =>
      intro h; rw [Multiset.lcm_cons] at h
      rcases hq.dvd_mul.mp (dvd_trans h
        ⟨Nat.gcd a s.lcm, (Nat.gcd_mul_lcm a s.lcm).symm.trans (mul_comm _ _)⟩) with ha | hs
      · exact ⟨a, Multiset.mem_cons_self a s, ha⟩
      · obtain ⟨l, hl, hql⟩ := ih hs; exact ⟨l, Multiset.mem_cons_of_mem hl, hql⟩
  obtain ⟨l, hl, hql⟩ := hmem _ hdvd; rw [Perm.cycleType_def, Multiset.mem_map] at hl
  rcases hl with ⟨c, hc, rfl⟩; exact ⟨c, hc, hql⟩

private theorem eq_zero_of_neg_eq_self_of_odd_card {A : Type*} [AddCommGroup A] [Fintype A]
    (hodd : Odd (Fintype.card A)) {x : A} (hx : -x = x) : x = 0 := by
  have h2 : 2 • x = 0 := by rw [two_nsmul]; nth_rw 1 [← hx]; exact neg_add_cancel x
  have hcop : Nat.Coprime 2 (Fintype.card A) := by
    rcases hodd with ⟨k, hk⟩; rw [hk, Nat.coprime_two_left]; exact ⟨k, rfl⟩
  have h1 := Nat.eq_one_of_dvd_coprimes hcop
    (addOrderOf_dvd_of_nsmul_eq_zero h2) addOrderOf_dvd_card
  have h0 := addOrderOf_nsmul_eq_zero x; rwa [h1, one_nsmul] at h0

private theorem even_card_of_neg_invariant {A : Type*} [AddCommGroup A] [Fintype A]
    (hodd : Odd (Fintype.card A)) (S : Finset A) (h0 : (0 : A) ∉ S)
    (hinv : ∀ x ∈ S, -x ∈ S) : Even S.card := by
  classical
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | ind k ih =>
    by_cases hS : S = ∅
    · subst hS; rw [← hn]; simp
    · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hS
      have hneg_ne : -x ≠ x := fun h ↦ h0 ((eq_zero_of_neg_eq_self_of_odd_card hodd h) ▸ hx)
      let S' : Finset A := (S.erase x).erase (-x)
      have hcard' : S'.card + 2 = S.card := by
        have h2 := Finset.card_erase_of_mem hx
        have h3 : S'.card = (S.erase x).card - 1 :=
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hneg_ne, hinv x hx⟩)
        have := Finset.one_lt_card.mpr ⟨x, hx, -x, hinv x hx, hneg_ne.symm⟩; omega
      have h0' : (0 : A) ∉ S' := fun h ↦ h0 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
      have hinv' : ∀ y ∈ S', -y ∈ S' := fun y hy ↦ by
        rw [Finset.mem_erase, Finset.mem_erase] at hy ⊢
        exact ⟨fun h ↦ hy.2.1 (neg_inj.mp h), fun h ↦ hy.1 (by rw [← neg_neg y, h]), hinv y hy.2.2⟩
      rw [← hn, ← hcard']; exact (ih S'.card (by omega) S' h0' hinv' rfl).add even_two

/-- In a finite abelian group $A$ of odd order, if $\zeta \in \mathrm{Sym}_0(A)$ has odd support
size, then $\tilde{\zeta} = \mathrm{inv} \circ \zeta \circ \mathrm{inv}$ has support distinct from
$\zeta$. -/
theorem not_support_tauTilde_eq_of_odd_card {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]
    (hodd : Odd (Fintype.card A)) {ζ : Equiv.Perm A} (hζ0 : ζ 0 = 0)
    (hζodd : Odd ζ.support.card) :
    ((negSymo A).1 * ζ * (negSymo A).1).support ≠ ζ.support := by
  intro heq
  have hconj : ((negSymo A).1 * ζ * (negSymo A).1).support =
      ζ.support.map (negSymo A).1.toEmbedding := by
    have hinv : (negSymo A).1⁻¹ = (negSymo A).1 := congrArg Subtype.val (negSymo_inv (A := A))
    rw [show (negSymo A).1 * ζ * (negSymo A).1 = (negSymo A).1 * ζ * (negSymo A).1⁻¹ by rw [hinv],
      Perm.support_conj]
  exact (Nat.not_even_iff_odd.mpr hζodd) (even_card_of_neg_invariant hodd ζ.support
    (Perm.notMem_support.mpr hζ0) fun x hx ↦ by
      rw [← heq, hconj, Finset.mem_map]; exact ⟨x, hx, negSymo_apply x⟩)

end CycleHelpers

/-! ### Section 5.1: Lemma 5.2 ($\tau$ of order divisible by a large prime) -/

section LargePrime

/-- Lemma 5.2 (slightly generalized, omitting the unused trivial-socle hypotheses): Let $A$ be a
finite abelian group of odd order $n \ge 5$, and let $\tau, \sigma \in \mathrm{Sym}_0(A)$ satisfy
$\sigma \in \mathrm{Aut}_{\mathrm{mag}}(A, \tau)$. If a prime $q \ge (n + 1)/2$ divides the order
of $\tau$, then $|\mathrm{Supp}(\sigma)| \le n - 2 - q$. -/
theorem card_support_le_of_large_prime_dvd_orderOf {A : Type*} [AddCommGroup A] [Fintype A]
    [DecidableEq A] (hodd : Odd (Fintype.card A)) (h5 : 5 ≤ Fintype.card A)
    {τ σ : symo A} (hσ : σ ∈ autMag τ)
    {q : ℕ} (hq : Nat.Prime q) (hq_ge : Fintype.card A + 1 ≤ 2 * q) (hq_dvd : q ∣ orderOf τ) :
    σ.1.support.card ≤ Fintype.card A - 2 - q := by
  have hqodd : Odd q := hq.odd_of_ne_two (by omega)
  obtain ⟨ζ, hζ_mem, hql⟩ := exists_mem_cycleFactors_dvd_of_prime_dvd_orderOf hq
    (by rwa [Subgroup.orderOf_coe])
  have hζ_cyc := (Perm.mem_cycleFactorsFinset_iff.mp hζ_mem).1
  have h0not : ∀ {π : symo A} {c : Perm A}, c ∈ π.1.cycleFactorsFinset → (0 : A) ∉ c.support :=
    fun {π _} hc h0 ↦ (Perm.notMem_support.mpr (symo_apply_zero π))
      (Perm.mem_cycleFactorsFinset_support_le hc h0)
  have hζ0_not := h0not hζ_mem
  have hζ_card : ζ.support.card = q := by
    have hle : ζ.support.card ≤ Fintype.card A - 1 := by
      simpa using Finset.card_le_card (Finset.subset_erase.mpr ⟨Finset.subset_univ _, hζ0_not⟩)
    have hpos := Finset.card_pos.mpr hζ_cyc.nonempty_support; rcases hql with ⟨k, hk⟩
    have : k = 1 := by
      rcases k with _ | _ | k
      · rw [mul_zero] at hk; omega
      · rfl
      · have : 2 * q ≤ q * (k + 1 + 1) := by rw [mul_comm]; exact Nat.mul_le_mul_left q (by omega)
        omega
    rw [hk, this, mul_one]
  have huniq : ∀ {π : symo A} {c₀ c : Perm A}, c₀ ∈ π.1.cycleFactorsFinset → c₀.support.card = q →
      c ∈ π.1.cycleFactorsFinset → c.support.card = q → c = c₀ := by
    intro π c₀ c hc₀ hc₀_card hc hc_card; by_contra hne
    have hdisj := Perm.disjoint_iff_disjoint_support.mp
      (Perm.cycleFactorsFinset_pairwise_disjoint π.1 hc hc₀ hne)
    have hcard := Finset.card_le_card (Finset.subset_erase.mpr
      ⟨Finset.subset_univ _, Finset.notMem_union.mpr ⟨h0not hc, h0not hc₀⟩⟩)
    rw [Finset.card_union_of_disjoint hdisj, hc_card, hc₀_card,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at hcard; omega
  obtain ⟨a, ha_lt, ha_eq⟩ := commute_cycle_pow_of_unique_length (commute_perm_of_mem_autMag hσ)
    hζ_mem (fun c hc hcard ↦ huniq hζ_mem hζ_card hc (hcard.trans hζ_card))
  rw [hζ_card] at ha_lt
  let ζt : Perm A := (negSymo A).1 * ζ * (negSymo A).1
  have hinv_neg : (negSymo A).1⁻¹ = (negSymo A).1 := congrArg Subtype.val (negSymo_inv (A := A))
  have hζt_mem : ζt ∈ (tauTilde τ).1.cycleFactorsFinset := by
    simpa [ζt, tauTilde_def, hinv_neg] using
      (Perm.mem_cycleFactorsFinset_conj τ.1 (negSymo A).1 ζ).mpr hζ_mem
  have hζt_card : ζt.support.card = q := by
    rw [show ζt = (negSymo A).1 * ζ * (negSymo A).1⁻¹ by dsimp only [ζt]; rw [hinv_neg],
      Perm.support_conj, Finset.card_map, hζ_card]
  have hζt_cyc := (Perm.mem_cycleFactorsFinset_iff.mp hζt_mem).1
  obtain ⟨b, hb_lt, hb_eq⟩ := commute_cycle_pow_of_unique_length
    (commute_tauTilde_perm_of_mem_autMag hσ) hζt_mem
    (fun c hc hcard ↦ huniq hζt_mem hζt_card hc (hcard.trans hζt_card))
  rw [hζt_card] at hb_lt
  have hpow_mem : ∀ {c : Perm A} {k : ℕ}, c.IsCycle → c.support.card = q → 0 < k → k < q →
      (∀ x ∈ c.support, σ.1 x = (c ^ k) x) →
      c ^ k ∈ σ.1.cycleFactorsFinset ∧ (c ^ k).support = c.support :=
    fun {c k} hc hcard hk0 hkq hkeq ↦ by
      have hcop : Nat.Coprime k (orderOf c) := by
        rw [hc.orderOf, hcard]
        exact (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk0 hkq)).symm
      have hsupp : (c ^ k).support = c.support :=
        Finset.Subset.antisymm (Perm.support_pow_le c k) fun x hx ↦ by
          rw [Perm.mem_support] at hx ⊢; intro hfix
          have hdvd := orderOf_dvd_of_pow_eq_one ((hc.pow_eq_one_iff' hx).mpr hfix)
          rw [hc.orderOf, hcard] at hdvd; exact absurd (Nat.le_of_dvd hk0 hdvd) (by omega)
      exact ⟨Perm.mem_cycleFactorsFinset_iff.mpr
        ⟨hc.pow_iff.mpr hcop, fun x hx ↦ (hkeq x (hsupp ▸ hx)).symm⟩, hsupp⟩
  have hsupp_ne : ζt.support ≠ ζ.support := not_support_tauTilde_eq_of_odd_card hodd
    (Perm.notMem_support.mp hζ0_not) (hζ_card ▸ hqodd)
  have hfix_bound : ∀ {c : Perm A}, c.support.card = q → (0 : A) ∉ c.support →
      (∀ x ∈ c.support, σ.1 x = x) → σ.1.support.card ≤ Fintype.card A - 1 - q :=
    fun {c} hcard h0c hfix ↦ by
      have hdisj : Disjoint σ.1.support (c.support ∪ {0}) := Finset.disjoint_right.mpr fun x hx ↦ by
        rw [Perm.notMem_support]; rcases Finset.mem_union.mp hx with hx | hx
        · exact hfix x hx
        · rw [Finset.mem_singleton.mp hx]; exact symo_apply_zero σ
      have hle := Finset.card_le_univ (σ.1.support ∪ (c.support ∪ {0}))
      rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr h0c), hcard,
        Finset.card_singleton] at hle; omega
  have ha0 : a = 0 := by
    by_contra ha_ne
    obtain ⟨hζa_mem, hζa_supp⟩ := hpow_mem hζ_cyc hζ_card (Nat.pos_of_ne_zero ha_ne) ha_lt ha_eq
    by_cases hb0 : b = 0
    · have := hfix_bound hζt_card (h0not hζt_mem) (fun x hx ↦ by simpa [hb0] using hb_eq x hx)
      have := Finset.card_le_card (Perm.mem_cycleFactorsFinset_support_le hζa_mem)
      rw [hζa_supp, hζ_card] at this; omega
    · obtain ⟨hζtb_mem, hζtb_supp⟩ := hpow_mem hζt_cyc hζt_card (Nat.pos_of_ne_zero hb0) hb_lt hb_eq
      have heq := huniq hζa_mem (by rw [hζa_supp, hζ_card]) hζtb_mem (by rw [hζtb_supp, hζt_card])
      exact hsupp_ne (by rw [← hζtb_supp, heq, hζa_supp])
  have hb0 : b = 0 := by
    by_contra hb_ne
    obtain ⟨hζtb_mem, hζtb_supp⟩ := hpow_mem hζt_cyc hζt_card (Nat.pos_of_ne_zero hb_ne) hb_lt hb_eq
    have := hfix_bound hζ_card hζ0_not (fun x hx ↦ by simpa [ha0] using ha_eq x hx)
    have := Finset.card_le_card (Perm.mem_cycleFactorsFinset_support_le hζtb_mem)
    rw [hζtb_supp, hζt_card] at this; omega
  subst ha0; subst hb0
  have hdisj : Disjoint σ.1.support (ζ.support ∪ ζt.support ∪ {0}) :=
    Finset.disjoint_right.mpr fun x hx ↦ by
      rw [Perm.notMem_support]; rw [Finset.mem_union, Finset.mem_union, Finset.mem_singleton] at hx
      rcases hx with (hx | hx) | rfl
      · simpa using ha_eq x hx
      · simpa using hb_eq x hx
      · exact symo_apply_zero σ
  have hstrict : ζ.support ⊂ ζ.support ∪ ζt.support :=
    Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, fun h ↦ hsupp_ne
      (Finset.eq_of_subset_of_card_le (h ▸ Finset.subset_union_right) (by rw [hζ_card, hζt_card]))⟩
  have htotal := Finset.card_le_univ (σ.1.support ∪ (ζ.support ∪ ζt.support ∪ {0}))
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_union_of_disjoint
    (Finset.disjoint_singleton_right.mpr (Finset.notMem_union.mpr ⟨hζ0_not, h0not hζt_mem⟩)),
    Finset.card_singleton] at htotal
  have := Finset.card_lt_card hstrict; omega

end LargePrime

/-! ### Section 5.2: The cyclic prime-power case ($A = C_{p^d}$) -/

section CyclicPrimePower

/-- The unique minimal nontrivial subgroup of $\mathrm{ZMod}(p^d)$ (of order $p$ when $p$ is prime
and $d \ge 1$), generated by $p^{d-1}$. -/
def minPrimePowerSubgroup (p d : ℕ) : AddSubgroup (ZMod (p ^ d)) :=
  AddSubgroup.zmultiples ((p ^ (d - 1) : ℕ) : ZMod (p ^ d))

theorem minPrimePowerSubgroup_def (p d : ℕ) :
    minPrimePowerSubgroup p d = AddSubgroup.zmultiples ((p ^ (d - 1) : ℕ) : ZMod (p ^ d)) := by rfl

private theorem card_minPrimePowerSubgroup {p d : ℕ} (hp : Nat.Prime p) (hd : 1 ≤ d) :
    Nat.card (minPrimePowerSubgroup p d) = p := by
  rw [minPrimePowerSubgroup_def, Nat.card_zmultiples,
    ZMod.addOrderOf_coe _ (pow_ne_zero d hp.ne_zero),
    Nat.gcd_eq_right (pow_dvd_pow p (by omega))]
  exact Nat.div_eq_of_eq_mul_right (pow_pos hp.pos _)
    (by rw [← pow_succ, Nat.sub_add_cancel hd] : p ^ (d - 1) * p = p ^ d).symm

private theorem addSubgroup_eq_of_card_eq_cyclic {A : Type*} [AddCommGroup A] [Finite A]
    [IsAddCyclic A] {H₁ H₂ : AddSubgroup A} (hcard : Nat.card H₁ = Nat.card H₂) : H₁ = H₂ := by
  obtain ⟨g, hg⟩ := isAddCyclic_iff_exists_zmultiples_eq_top.mp ‹IsAddCyclic A›
  obtain ⟨i, rfl⟩ := AddSubgroup.exists_zmultiples_eq_of_zmultiples_eq_top hg H₁
  obtain ⟨j, rfl⟩ := AddSubgroup.exists_zmultiples_eq_of_zmultiples_eq_top hg H₂
  have h1 := AddSubgroup.card_mul_index (AddSubgroup.zmultiples (i • g))
  have h2 := AddSubgroup.card_mul_index (AddSubgroup.zmultiples (j • g))
  have hidx := Nat.eq_of_mul_eq_mul_left (hcard ▸ Nat.card_pos) ((hcard ▸ h1).trans h2.symm)
  rw [AddSubgroup.index_zmultiples_zsmul hg, AddSubgroup.index_zmultiples_zsmul hg] at hidx
  exact (AddSubgroup.zmultiples_eq_zmultiples_iff' g i j).mpr hidx

private theorem minPrimePowerSubgroup_le_of_ne_bot {p d : ℕ} (hp : Nat.Prime p) (hd : 1 ≤ d)
    {H : AddSubgroup (ZMod (p ^ d))} (hH : H ≠ ⊥) : minPrimePowerSubgroup p d ≤ H := by
  have : NeZero (p ^ d) := ⟨pow_ne_zero d hp.ne_zero⟩
  obtain ⟨x, hxH, hx0⟩ : ∃ x ∈ H, x ≠ 0 := by
    by_contra hall; push Not at hall
    exact hH (AddSubgroup.ext fun x ↦ ⟨hall x, fun h ↦ h ▸ H.zero_mem⟩)
  have hdvd : addOrderOf x ∣ p ^ d := by simpa [ZMod.card] using addOrderOf_dvd_card (x := x)
  have hne1 : addOrderOf x ≠ 1 := fun h ↦
    hx0 (by have h0 := addOrderOf_nsmul_eq_zero x; rwa [h, one_nsmul] at h0)
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  have hpdvd : p ∣ addOrderOf x := hk ▸ dvd_pow_self p (fun h ↦ hne1 (by rw [hk, h, pow_zero]))
  let y : ZMod (p ^ d) := (addOrderOf x / p) • x
  have hy_ord : addOrderOf y = p := by
    have hpos := addOrderOf_pos_iff.mpr (isOfFinAddOrder_of_finite x)
    have hdiv_pos : 0 < addOrderOf x / p := Nat.div_pos (Nat.le_of_dvd hpos hpdvd) hp.pos
    have hmul : addOrderOf x / p * p = addOrderOf x := Nat.div_mul_cancel hpdvd
    rw [addOrderOf_nsmul' x (Nat.ne_of_gt hdiv_pos), Nat.gcd_eq_right ⟨p, hmul.symm⟩]
    exact Nat.div_eq_of_eq_mul_right hdiv_pos hmul.symm
  rw [addSubgroup_eq_of_card_eq_cyclic (H₁ := minPrimePowerSubgroup p d)
    (H₂ := AddSubgroup.zmultiples y)
    (by rw [card_minPrimePowerSubgroup hp hd, Nat.card_zmultiples, hy_ord]),
    AddSubgroup.zmultiples_le]
  exact H.nsmul_mem hxH _

/-- Equation (`M-Soc`): in $C_{p^d}$, $\mathrm{Soc}(A, \tau) \neq \{0\}$ if and only if the unique
minimal nontrivial subgroup $M$ is contained in $\mathrm{Soc}(A, \tau)$. -/
theorem socle_ne_bot_iff_minSubgroup_le {p d : ℕ} (hp : Nat.Prime p) (hd : 1 ≤ d)
    (τ : symo (ZMod (p ^ d))) : socle τ ≠ ⊥ ↔ minPrimePowerSubgroup p d ≤ socle τ := by
  refine ⟨minPrimePowerSubgroup_le_of_ne_bot hp hd, fun hle hbot ↦ ?_⟩
  rw [hbot, le_bot_iff] at hle; have hcard := card_minPrimePowerSubgroup hp hd; rw [hle] at hcard
  have h1 : Nat.card (⊥ : AddSubgroup (ZMod (p ^ d))) = 1 := by simp
  have := hp.two_le; omega

/-- Pointwise form of Equation (`M-Soc`): in $C_{p^d}$, $\mathrm{Soc}(A, \tau) \neq \{0\}$ if and
only if $\tau(a + b) = \tau(a) + \tau(b)$ for all $a \in M$ and $b \in C_{p^d}$. -/
theorem socle_ne_bot_iff_forall_minSubgroup {p d : ℕ} (hp : Nat.Prime p) (hd : 1 ≤ d)
    (τ : symo (ZMod (p ^ d))) :
    socle τ ≠ ⊥ ↔
      ∀ a ∈ minPrimePowerSubgroup p d, ∀ b : ZMod (p ^ d), τ.1 (a + b) = τ.1 a + τ.1 b := by
  rw [socle_ne_bot_iff_minSubgroup_le hp hd]
  refine ⟨fun hle a ha b ↦ ?_, fun h a ha ↦ mem_socle_iff.mpr fun b ↦ ?_⟩
  · have := (mem_socle_iff.mp (hle ha)) b; rwa [add_comm, add_comm (τ.1 b)] at this
  · have := h a ha b; rwa [add_comm, add_comm (τ.1 a)] at this

/-- Proposition 5.3: in $C_{p^d}$, if $\mathrm{Soc}(A, \rho) \neq \{0\}$ and
$\mathrm{Soc}(A, \tau) \neq \{0\}$, then $\mathrm{Soc}(A, \rho \tau) \neq \{0\}$. -/
theorem socle_mul_ne_bot {p d : ℕ} (hp : Nat.Prime p) (hd : 1 ≤ d)
    {ρ τ : symo (ZMod (p ^ d))} (hρ : socle ρ ≠ ⊥) (hτ : socle τ ≠ ⊥) :
    socle (ρ * τ) ≠ ⊥ := by
  have : NeZero (p ^ d) := ⟨pow_ne_zero d hp.ne_zero⟩
  have hτM := (socle_ne_bot_iff_minSubgroup_le hp hd τ).mp hτ
  have hτ_pres : ∀ a ∈ minPrimePowerSubgroup p d, τ.1 a ∈ minPrimePowerSubgroup p d := by
    let f : minPrimePowerSubgroup p d →+ ZMod (p ^ d) :=
      ⟨⟨fun x ↦ τ.1 x.1, symo_apply_zero τ⟩, fun x y ↦ (mem_socle_iff.mp (hτM y.2)) x.1⟩
    have hcard : Nat.card f.range = Nat.card (minPrimePowerSubgroup p d) :=
      Nat.card_congr (Equiv.ofBijective (fun x ↦ (⟨f x, ⟨x, rfl⟩⟩ : f.range))
        ⟨fun _ _ h ↦ Subtype.ext (τ.1.injective (congrArg Subtype.val h)),
          fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩).symm
    exact fun a ha ↦ (addSubgroup_eq_of_card_eq_cyclic hcard) ▸ ⟨⟨a, ha⟩, rfl⟩
  rw [socle_ne_bot_iff_forall_minSubgroup hp hd]; intro a ha b; simp only [symo_mul_apply]
  rw [(socle_ne_bot_iff_forall_minSubgroup hp hd τ).mp hτ a ha b,
    (socle_ne_bot_iff_forall_minSubgroup hp hd ρ).mp hρ (τ.1 a) (hτ_pres a ha) (τ.1 b)]

private theorem exists_pow_prime_order_or_isSpecial_aux {p d : ℕ} (hp : Nat.Prime p) (hd : 1 ≤ d)
    {τ : symo (ZMod (p ^ d))} :
    ∀ (m : ℕ) (σ : symo (ZMod (p ^ d))),
      orderOf σ = m → σ ∈ autMag τ → socle σ = ⊥ →
      ∃ k : ℕ, σ ^ k ∈ autMag τ ∧ socle (σ ^ k) = ⊥ ∧
        (Nat.Prime (orderOf (σ ^ k)) ∨ IsSpecial (σ ^ k)) := by
  have : NeZero (p ^ d) := ⟨pow_ne_zero d hp.ne_zero⟩
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro σ hord hσ hsoc
    have hm_pos : 0 < m := hord ▸ orderOf_pos_iff.mpr (isOfFinOrder_of_finite σ)
    have hm_gt1 : 1 < m := by
      have : m ≠ 1 := fun h1 ↦ by
        have hσ1 : σ = 1 := orderOf_eq_one_iff.mp (hord.trans h1); subst hσ1
        exact ((socle_ne_bot_iff_minSubgroup_le hp hd 1).mpr (by rw [socle_one]; exact le_top)) hsoc
      omega
    let q := m.minFac; have hq : Nat.Prime q := Nat.minFac_prime (by omega)
    let e := m.factorization q
    have he_pos : 0 < e := Nat.Prime.factorization_pos_of_dvd hq (by omega) (Nat.minFac_dvd m)
    let a := q ^ e; let b := m / a
    have ha_dvd : a ∣ m := Nat.ordProj_dvd m q; have hab : a * b = m := Nat.mul_div_cancel' ha_dvd
    have ha_gt1 : 1 < a := one_lt_pow₀ hq.one_lt (by omega)
    by_cases hb1 : b = 1
    · have hord_qe : orderOf σ = q ^ e := hord.trans (by rw [← hab, hb1, mul_one])
      have hord_pow : ∀ j ≤ e, orderOf (σ ^ (q ^ j)) = q ^ (e - j) := fun j hj ↦ by
        rw [orderOf_pow' σ (pow_ne_zero _ hq.ne_zero), hord_qe,
          Nat.gcd_eq_right (pow_dvd_pow q hj)]
        exact Nat.div_eq_of_eq_mul_right (pow_pos hq.pos _)
          (by rw [← pow_add, Nat.add_sub_cancel' hj] : q ^ j * q ^ (e - j) = q ^ e).symm
      by_cases he1 : e = 1
      · exact ⟨1, by simpa using hσ, by simpa using hsoc, Or.inl (by simpa [hord_qe, he1] using hq)⟩
      · by_cases htop : socle (σ ^ (q ^ (e - 1))) = ⊥
        · refine ⟨q ^ (e - 1), (autMag τ).pow_mem hσ _, htop, Or.inl ?_⟩
          rw [hord_pow (e - 1) (by omega), show e - (e - 1) = 1 by omega, pow_one]; exact hq
        · classical
          have hex : ∃ h : ℕ, socle (σ ^ (q ^ h)) ≠ ⊥ := ⟨e - 1, htop⟩; let h := Nat.find hex
          have hh_spec : socle (σ ^ (q ^ h)) ≠ ⊥ := Nat.find_spec hex
          have hh_le : h ≤ e - 1 := Nat.find_min' hex htop
          have hh_ne0 : h ≠ 0 := fun h0 ↦ hh_spec (by rw [h0, pow_zero, pow_one]; exact hsoc)
          have hhm1 : socle (σ ^ (q ^ (h - 1))) = ⊥ :=
            by_contra fun hne ↦ Nat.find_min hex (show h - 1 < h by omega) hne
          exact ⟨q ^ (h - 1), (autMag τ).pow_mem hσ _, hhm1, Or.inr ((isSpecial_iff _).mpr
            ⟨q, e - (h - 1), hq, by omega, hord_pow (h - 1) (by omega), by
              rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel (by omega)]; exact hh_spec⟩)⟩
    · have hb_pos : 0 < b := Nat.div_pos (Nat.le_of_dvd hm_pos ha_dvd) (by omega)
      have hb_gt1 : 1 < b := (by omega)
      have hcop : Nat.Coprime a b := (hq.coprime_iff_not_dvd.mpr fun ⟨t, ht⟩ ↦ by
        have hle : q ^ (e + 1) ∣ m := ⟨t, by rw [← hab, ht, pow_succ]; ring⟩
        have := (hq.pow_dvd_iff_le_factorization (by omega)).mp hle; omega).pow_left e
      obtain ⟨x, _, hx⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop.symm ha_gt1
      obtain ⟨y, _, hy⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hb_gt1
      have hmod_m : (b * x + a * y) ≡ 1 [MOD m] := hab ▸
        (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
          ⟨by rw [Nat.ModEq, Nat.add_mod, Nat.mul_mod_right, add_zero, Nat.mod_mod, hx,
              Nat.mod_eq_of_lt ha_gt1],
           by rw [Nat.ModEq, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod, hy,
              Nat.mod_eq_of_lt hb_gt1]⟩
      have hσ_split : σ = σ ^ (b * x) * σ ^ (a * y) := by
        calc σ = σ ^ (1 % orderOf σ) := by rw [hord, Nat.mod_eq_of_lt hm_gt1, pow_one]
          _ = σ ^ ((b * x + a * y) % orderOf σ) := by rw [hord]; exact congrArg (σ ^ ·) hmod_m.symm
          _ = σ ^ (b * x) * σ ^ (a * y) := by rw [pow_mod_orderOf, pow_add]
      have hstep : ∀ u v r : ℕ, u * v = m → 1 < u → 1 < v → socle (σ ^ (v * r)) = ⊥ →
          ∃ k, σ ^ k ∈ autMag τ ∧ socle (σ ^ k) = ⊥ ∧
            (Nat.Prime (orderOf (σ ^ k)) ∨ IsSpecial (σ ^ k)) := fun u v r huv hu1 hv1 hvsoc ↦ by
        have hlt : orderOf (σ ^ (v * r)) < m := by
          have hdvd := orderOf_dvd_of_pow_eq_one (show (σ ^ (v * r)) ^ u = 1 by
            rw [← pow_mul, show v * r * u = m * r by rw [← huv]; ring, pow_mul, ← hord,
              pow_orderOf_eq_one, one_pow])
          have := Nat.le_of_dvd (by omega) hdvd; nlinarith
        obtain ⟨k', hk1, hk2, hk3⟩ := ih _ hlt _ rfl ((autMag τ).pow_mem hσ _) hvsoc
        rw [← pow_mul] at hk1 hk2 hk3; exact ⟨v * r * k', hk1, hk2, hk3⟩
      by_cases h1 : socle (σ ^ (b * x)) = ⊥
      · exact hstep a b x hab ha_gt1 hb_gt1 h1
      · exact hstep b a y (mul_comm a b ▸ hab) hb_gt1 ha_gt1 (by_contra fun h2ne ↦
          (hσ_split.symm ▸ socle_mul_ne_bot hp hd h1 h2ne) hsoc)

/-- Proposition 5.5: in $C_{p^d}$, if $\sigma \in \mathrm{Aut}_{\mathrm{mag}}(A, \tau)$ has
trivial socle, then some power $\sigma^k$ still lies in $\mathrm{Aut}_{\mathrm{mag}}(A, \tau)$ with
trivial socle and either has prime order or is special. -/
theorem exists_pow_prime_order_or_isSpecial {p d : ℕ} (hp : Nat.Prime p) (hd : 1 ≤ d)
    {τ σ : symo (ZMod (p ^ d))} (hσ : σ ∈ autMag τ) (hsoc : socle σ = ⊥) :
    ∃ k : ℕ, σ ^ k ∈ autMag τ ∧ socle (σ ^ k) = ⊥ ∧
      (Nat.Prime (orderOf (σ ^ k)) ∨ IsSpecial (σ ^ k)) :=
  exists_pow_prime_order_or_isSpecial_aux hp hd (orderOf σ) σ rfl hσ hsoc

/-- Proposition 5.6: if Conjecture 1.2 fails for $C_{p^d}$, then there exist $\tau, \sigma$ with
$\sigma \in \mathrm{Aut}_{\mathrm{mag}}(A, \tau)$ and trivial socles such that each of $\tau$ and
$\sigma$ either has prime order or is special. -/
theorem exists_counterexample_pair_prime_or_isSpecial {p d : ℕ} (hp : Nat.Prime p) (hd : 1 ≤ d)
    (h : ¬ ConjectureHoldsFor (ZMod (p ^ d))) :
    ∃ τ σ : symo (ZMod (p ^ d)),
      σ ∈ autMag τ ∧ socle τ = ⊥ ∧ socle σ = ⊥ ∧
      (Nat.Prime (orderOf τ) ∨ IsSpecial τ) ∧ (Nat.Prime (orderOf σ) ∨ IsSpecial σ) := by
  rw [conjectureHoldsFor_def] at h; push Not at h; rcases h with ⟨τ, σ, hσ, hτsoc, hσsoc⟩
  obtain ⟨k, hσk_mem, hσk_soc, hσk_kind⟩ := exists_pow_prime_order_or_isSpecial hp hd hσ hσsoc
  obtain ⟨j, hτj_mem, hτj_soc, hτj_kind⟩ :=
    exists_pow_prime_order_or_isSpecial hp hd ((mem_autMag_comm τ (σ ^ k)).mp hσk_mem) hτsoc
  exact ⟨τ ^ j, σ ^ k, (mem_autMag_comm (τ ^ j) (σ ^ k)).mpr hτj_mem, hτj_soc, hσk_soc,
    hτj_kind, hσk_kind⟩

/-- Corollary 5.7: for $p \ge 3$ prime and $p^d \ge 5$, if Conjecture 1.2 fails for $C_{p^d}$, then
there is a counterexample $\tau$ which either has prime order $q \le (p^d - 1)/2$ or is special. -/
theorem exists_counterexample_small_prime_or_isSpecial {p d : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p)
    (hd : 1 ≤ d) (h5 : 5 ≤ p ^ d) (h : ¬ ConjectureHoldsFor (ZMod (p ^ d))) :
    ∃ τ : symo (ZMod (p ^ d)),
      IsCounterexample τ ∧
        ((Nat.Prime (orderOf τ) ∧ 2 * orderOf τ ≤ p ^ d - 1) ∨ IsSpecial τ) := by
  have : NeZero (p ^ d) := ⟨pow_ne_zero d hp.ne_zero⟩
  obtain ⟨τ, σ, hσ, hτsoc, hσsoc, hτkind, hσkind⟩ :=
    exists_counterexample_pair_prime_or_isSpecial hp hd h
  have hτ_ce : IsCounterexample τ := (isCounterexample_iff τ).mpr ⟨hτsoc, σ, hσ, hσsoc⟩
  have hσ_ce : IsCounterexample σ :=
    (isCounterexample_iff σ).mpr ⟨hσsoc, τ, (mem_autMag_comm τ σ).mp hσ, hτsoc⟩
  rcases hτkind with hτp | hτsp
  · by_cases hsmall : 2 * orderOf τ ≤ p ^ d - 1
    · exact ⟨τ, hτ_ce, Or.inl ⟨hτp, hsmall⟩⟩
    · have hodd_pd : Odd (Fintype.card (ZMod (p ^ d))) := by
        rw [ZMod.card]; exact (hp.odd_of_ne_two (by omega)).pow
      have hge : Fintype.card (ZMod (p ^ d)) + 1 ≤ 2 * orderOf τ := by
        rw [ZMod.card]; rcases (hp.odd_of_ne_two (by omega)).pow (n := d) with ⟨m, hm⟩; omega
      have hsupp := card_support_le_of_large_prime_dvd_orderOf hodd_pd
        (by simpa [ZMod.card] using h5) hσ hτp hge dvd_rfl
      rw [ZMod.card] at hsupp; refine ⟨σ, hσ_ce, hσkind.imp (fun hσp ↦ ⟨hσp, ?_⟩) id⟩
      obtain ⟨c, hc, hrl⟩ := exists_mem_cycleFactors_dvd_of_prime_dvd_orderOf hσp
        (by rw [Subgroup.orderOf_coe])
      have := Nat.le_of_dvd (Finset.card_pos.mpr
        (Perm.mem_cycleFactorsFinset_iff.mp hc).1.nonempty_support) hrl
      have := Finset.card_le_card (Perm.mem_cycleFactorsFinset_support_le hc)
      rw [ZMod.card] at hge; omega
  · exact ⟨τ, hτ_ce, Or.inr hτsp⟩

/-- Proposition 5.8: if $\sigma \in \mathrm{Sym}_0(C_p)$ ($p$ prime) is special of order $q^e$
($q$ prime, $e \ge 2$), then $\sigma^q \in \mathrm{Aut}_{\mathrm{gp}}(C_p)$, $q^e \mid (p - 1)$,
and $\sigma$ consists of $(p - 1)/q^e$ cycles of length $q^e$. -/
theorem isSpecial_prime_props {p : ℕ} [NeZero p] (hp : Nat.Prime p) {σ : symo (ZMod p)} {q e : ℕ}
    (hq : Nat.Prime q) (he : 2 ≤ e) (hord : orderOf σ = q ^ e) (hsoc : socle (σ ^ q) ≠ ⊥) :
    σ ^ q ∈ addAutSubgroup (ZMod p) ∧ q ^ e ∣ (p - 1) ∧
      (∀ c ∈ σ.1.cycleFactorsFinset, c.support.card = q ^ e) ∧
      σ.1.cycleFactorsFinset.card = (p - 1) / q ^ e := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have : Fact (Nat.card (ZMod p)).Prime := ⟨by simpa [Nat.card_eq_fintype_card, ZMod.card] using hp⟩
  have haddAut : σ ^ q ∈ addAutSubgroup (ZMod p) := socle_eq_top_iff.mp <|
    (AddSubgroup.eq_bot_or_eq_top_of_prime_card (socle (σ ^ q))).resolve_left hsoc
  have haddAut_fix : ∀ {α : symo (ZMod p)}, α ∈ addAutSubgroup (ZMod p) → α ≠ 1 →
      ∀ x : ZMod p, α.1 x = x → x = 0 := fun {α} hα hα1 x hx ↦ by
    have hlin : ∀ z : ZMod p, α.1 z = z * α.1 1 := fun z ↦ by
      have hnat : ∀ k : ℕ, α.1 (k : ZMod p) = (k : ZMod p) * α.1 1 := Nat.rec (by simp)
        fun k ih ↦ by push_cast; rw [mem_addAutSubgroup_iff.mp hα, ih, add_mul, one_mul]
      simpa [ZMod.natCast_zmod_val] using hnat z.val
    have hu_ne : α.1 1 ≠ 1 := fun hu1 ↦ hα1 (by ext z; rw [hlin z, hu1, mul_one]; rfl)
    exact (mul_eq_zero.mp (show x * (α.1 1 - 1) = 0 by
      rw [mul_sub, mul_one, ← hlin x, hx, sub_self])).resolve_right (sub_ne_zero.mpr hu_ne)
  have hord_q : orderOf (σ ^ q) = q ^ (e - 1) := by
    rw [orderOf_pow' σ hq.ne_zero, hord, Nat.gcd_eq_right (dvd_pow_self q (by omega))]
    exact Nat.div_eq_of_eq_mul_right hq.pos
      (by rw [← pow_succ', Nat.sub_add_cancel (by omega)] : q * q ^ (e - 1) = q ^ e).symm
  have hσq_ne1 : σ ^ q ≠ 1 := fun h1 ↦ by
    have hord1 := orderOf_eq_one_iff.mpr h1; rw [hord_q] at hord1
    have := one_lt_pow₀ hq.one_lt (show e - 1 ≠ 0 by omega); omega
  have hsupp_eq : σ.1.support = Finset.univ.erase 0 := by
    ext x; simp only [Perm.mem_support, Finset.mem_erase, Finset.mem_univ, and_true]
    refine ⟨fun hx hx0 ↦ hx (hx0 ▸ symo_apply_zero σ), fun hx0 hfix ↦ ?_⟩
    have hpow : ∀ k : ℕ, (σ ^ k).1 x = x :=
      Nat.rec rfl fun k ih ↦ by rw [pow_succ', symo_mul_apply, ih, hfix]
    exact hx0 (haddAut_fix haddAut hσq_ne1 x (hpow q))
  have hcycle_len : ∀ c ∈ σ.1.cycleFactorsFinset, c.support.card = q ^ e := fun c hc ↦ by
    have hcyc := (Perm.mem_cycleFactorsFinset_iff.mp hc).1; obtain ⟨x, hx⟩ := hcyc.nonempty_support
    have hx0 : x ≠ 0 :=
      (Finset.mem_erase.mp (hsupp_eq ▸ Perm.mem_cycleFactorsFinset_support_le hc hx)).1
    have hpow_σ : ∀ k : ℕ, (c ^ k) x = (σ ^ k).1 x := fun k ↦ by
      rw [Perm.cycle_is_cycleOf hx hc, Perm.cycleOf_pow_apply_self]; rfl
    have hdvd_qe : c.support.card ∣ q ^ e := hcyc.orderOf ▸ orderOf_dvd_of_pow_eq_one
      ((hcyc.pow_eq_one_iff' (Perm.mem_support.mp hx)).mpr
        (by rw [hpow_σ, ← hord, pow_orderOf_eq_one]; rfl))
    obtain ⟨j, hj_le, hj_eq⟩ := (Nat.dvd_prime_pow hq).mp hdvd_qe
    have hj_pos : 1 ≤ j := Nat.pos_of_ne_zero fun h ↦ by
      have := hcyc.two_le_card_support; rw [h, pow_zero] at hj_eq; omega
    have hj_eq_e : j = e := by
      by_contra hne; let β : symo (ZMod p) := (σ ^ q) ^ (q ^ (j - 1))
      have hβ_ne1 : β ≠ 1 := fun hβ1 ↦ by
        have hdvd := orderOf_dvd_of_pow_eq_one hβ1; rw [hord_q] at hdvd
        have := Nat.le_of_dvd (pow_pos hq.pos _) hdvd
        have := Nat.pow_lt_pow_right hq.one_lt (show j - 1 < e - 1 by omega); omega
      have hβ_fix : β.1 x = x := by
        change ((σ ^ q) ^ (q ^ (j - 1))).1 x = x
        rw [← pow_mul, ← pow_succ', Nat.sub_add_cancel hj_pos, ← hpow_σ, ← hj_eq, ← hcyc.orderOf,
          pow_orderOf_eq_one]; rfl
      exact hx0 (haddAut_fix ((addAutSubgroup (ZMod p)).pow_mem haddAut _) hβ_ne1 x hβ_fix)
    rw [hj_eq, hj_eq_e]
  have hsum : σ.1.cycleFactorsFinset.card * q ^ e = p - 1 := by
    have hcard_bi : σ.1.support.card = ∑ c ∈ σ.1.cycleFactorsFinset, c.support.card := by
      rw [show σ.1.support = σ.1.cycleFactorsFinset.biUnion Perm.support by
        ext x; rw [Finset.mem_biUnion, Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset],
        Finset.card_biUnion]
      exact fun _ hc₁ _ hc₂ hne ↦ Perm.disjoint_iff_disjoint_support.mp
        (Perm.cycleFactorsFinset_pairwise_disjoint σ.1 hc₁ hc₂ hne)
    rw [hsupp_eq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card,
      Finset.sum_congr rfl hcycle_len, Finset.sum_const, smul_eq_mul] at hcard_bi
    exact hcard_bi.symm
  exact ⟨haddAut, ⟨σ.1.cycleFactorsFinset.card, by rw [← hsum, mul_comm]⟩, hcycle_len,
    (Nat.div_eq_of_eq_mul_left (pow_pos hq.pos e) hsum.symm).symm⟩

end CyclicPrimePower

end Papers.arxiv_2609_20028
