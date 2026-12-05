module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergiy Koshkin, Jaeho Lee, "N-ary groups of
   panmagic permutations from the Post coset theorem", arXiv:2606.23735,
   https://arxiv.org/abs/2606.23735, DOI: https://doi.org/10.1016/j.disc.2025.114467. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Papers.arxiv_2606_23735.SquareRoots

import Mathlib.Data.ZMod.QuotientRing
import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# Unit Quadratic Residues, Square-Cyclic Moduli, and Panmagic Square Orders

This module formalizes the unit quadratic-residue subgroups, square-cyclic moduli, $-1 \in QR_n$
prime-factor criteria, and achievable multiplicative orders of panmagic squares modulo
$\mathrm{rad}(n)$ from Sections 6–7 (`\label{SlopeSq}`, `\eqref{GAhomomorphism}`, `\label{SqCyc}`,
`\label{QRndec}`, `\label{PanTerComp}`, `\label{PmagOrders}`) of Sergiy Koshkin and Jaeho Lee,
*$N$-ary groups of panmagic permutations from the Post coset theorem* (`arXiv:2606.23735`):
1. **Unit quadratic residues and quotient isomorphisms**: `quadraticResidues` ($QR_n$), the first
   isomorphism $(\mathbb{Z}/n\mathbb{Z})^\times / \sqrt{1}_n \simeq^* QR_n$ and its lifted radical
   counterpart $(\mathbb{Z}/n\mathbb{Z})^\times / \sqrt{1}_n^\# \simeq^* QR_{\mathrm{rad}(n)}$, and
   exact cardinalities for odd $n$.
2. **Square-cyclic numbers and primary decomposition**: `IsSquareCyclic`, `IsSquarePrimitiveRoot`,
   generator equivalence, the Chinese Remainder isomorphism
   $QR_n \simeq^* \prod_{p \mid n} QR_{p^{\nu_p(n)}}$, and pairwise-coprime half-totient criteria
   for $QR_n$ and $QR_{\mathrm{rad}(n)}$ (`\label{QRndec}`).
3. **$-1 \in QR_n$ and panmagic square orders modulo $\mathrm{rad}(n)$**: characterizations of
   $-1 \in QR_n$ and $-1 \in QR_{\mathrm{rad}(n)}$ via $4k + 1$ prime factors
   (`\label{PanTerComp}`), and exact divisibility / non-coprimality conditions for
   $h = \mathrm{ord}_{\mathrm{rad}(n)}(a^2)$ with $a$ panmagic (`\label{PmagOrders}`).

## Main declarations

- `Papers.«arxiv-2606.23735».quadraticResidues`,
  `Papers.«arxiv-2606.23735».unitsQuotientUnitSqrtOneEquiv`,
  `Papers.«arxiv-2606.23735».unitsQuotientLiftedUnitSqrtOneEquiv`,
  `Papers.«arxiv-2606.23735».natCard_quadraticResidues`,
  `Papers.«arxiv-2606.23735».natCard_quadraticResidues_radical`.
- `Papers.«arxiv-2606.23735».IsSquareCyclic`, `Papers.«arxiv-2606.23735».IsSquarePrimitiveRoot`,
  `Papers.«arxiv-2606.23735».exists_isSquarePrimitiveRoot_iff_isSquareCyclic`,
  `Papers.«arxiv-2606.23735».quadraticResiduesPiEquiv`,
  `Papers.«arxiv-2606.23735».isSquareCyclic_iff_pairwise_coprime`,
  `Papers.«arxiv-2606.23735».isSquareCyclic_radical_iff_pairwise_coprime`.
- `Papers.«arxiv-2606.23735».neg_one_mem_quadraticResidues_iff`,
  `Papers.«arxiv-2606.23735».neg_one_mem_quadraticResidues_radical_iff`,
  `Papers.«arxiv-2606.23735».neg_one_mem_quadraticResidues_iff_exists_four_mul_add_one`,
  `Papers.«arxiv-2606.23735».neg_one_mem_quadraticResidues_radical_iff_exists_four_mul_add_one`,
  `Papers.«arxiv-2606.23735».exists_isUnit_sq_sub_one_orderOf_sq_radical_iff`.

## Source correspondence

- `CompPanMag.tex` (`arXiv:2606.23735`):
  - Section 6.1 (`\label{SlopeSq}`, `\eqref{GAhomomorphism}`, lines 377–386): `quadraticResidues`,
    `unitsQuotientUnitSqrtOneEquiv`, `unitsQuotientLiftedUnitSqrtOneEquiv`,
    `natCard_quadraticResidues`, `natCard_quadraticResidues_radical`.
  - Section 6.2 (`\label{SqCyc}`, `\label{QRndec}`, `\eqref{QRndecomp}`, lines 393–409):
    `IsSquareCyclic`, `IsSquarePrimitiveRoot`, `exists_isSquarePrimitiveRoot_iff_isSquareCyclic`,
    `quadraticResiduesPiEquiv`, `isSquareCyclic_iff_pairwise_coprime`,
    `isSquareCyclic_radical_iff_pairwise_coprime`.
  - Section 7 (`\label{PanTerComp}`, `\label{PmagOrders}`, lines 436–472):
    `neg_one_mem_quadraticResidues_iff`, `neg_one_mem_quadraticResidues_radical_iff`,
    `neg_one_mem_quadraticResidues_iff_exists_four_mul_add_one`,
    `neg_one_mem_quadraticResidues_radical_iff_exists_four_mul_add_one`,
    `exists_isUnit_sq_sub_one_orderOf_sq_radical_iff`.
-/

public section

namespace Papers.arxiv_2606_23735

private lemma mulEquiv_orderOf_eq {G H : Type*} [Group G] [Group H] (e : G ≃* H) (x : G) :
    orderOf (e x) = orderOf x :=
  orderOf_injective e.toMonoidHom e.injective x

private lemma castHom_eq_val_cast {d n : ℕ} [NeZero n] (hd : d ∣ n) (x : ZMod n) :
    ZMod.castHom hd (ZMod d) x = (x.val : ZMod d) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  simp

private lemma coe_unitsMap_eq_val_cast {d n : ℕ} [NeZero n] (hd : d ∣ n) (a : (ZMod n)ˣ) :
    ((ZMod.unitsMap hd a : (ZMod d)ˣ) : ZMod d) = ((a : ZMod n).val : ZMod d) := by
  rw [ZMod.unitsMap_def, Units.coe_map, MonoidHom.coe_ofClass, castHom_eq_val_cast]

private noncomputable def unitsEquivPi {n : ℕ} (hn : n ≠ 0) :
    (ZMod n)ˣ ≃* ((p : n.primeFactors) → (ZMod (p.1 ^ n.factorization p.1))ˣ) :=
  (Units.mapEquiv (ZMod.equivPi n hn).toMulEquiv).trans MulEquiv.piUnits

private lemma unitsEquivPi_apply {n : ℕ} (hn : n ≠ 0) (a : (ZMod n)ˣ) (p : n.primeFactors) :
    unitsEquivPi hn a p = ZMod.unitsMap (Nat.ordProj_dvd n p.1) a := by
  ext
  have hhom : (Pi.evalRingHom (fun q : n.primeFactors ↦ ZMod (q.1 ^ n.factorization q.1)) p).comp
      (ZMod.equivPi n hn).toRingHom =
      ZMod.castHom (Nat.ordProj_dvd n p.1) (ZMod (p.1 ^ n.factorization p.1)) :=
    Subsingleton.elim _ _
  exact DFunLike.congr_fun hhom (a : ZMod n)

private lemma totient_eq_div_radical_mul_totient_radical (n : ℕ) :
    n.totient = (n / UniqueFactorizationMonoid.radical n) *
      (UniqueFactorizationMonoid.radical n).totient := by
  set R := UniqueFactorizationMonoid.radical n
  rw [Nat.totient_eq_div_primeFactors_mul n, Nat.totient_eq_div_primeFactors_mul R,
    Nat.primeFactors_radical, ← Nat.radical_eq_prod_primeFactors,
    Nat.div_self (Nat.pos_of_ne_zero UniqueFactorizationMonoid.radical_ne_zero), one_mul]

private lemma radical_factorization_eq_one {n p : ℕ} (hp : p ∈ n.primeFactors) :
    (UniqueFactorizationMonoid.radical n).factorization p = 1 := by
  set R := UniqueFactorizationMonoid.radical n
  have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpR : p ∈ R.primeFactors := by rwa [Nat.primeFactors_radical]
  have hge : 1 ≤ R.factorization p :=
    (hprime.dvd_iff_one_le_factorization UniqueFactorizationMonoid.radical_ne_zero).mp
      (Nat.dvd_of_mem_primeFactors hpR)
  have hle : R.factorization p ≤ 1 := by
    by_contra! hlt
    have hdvd : p * p ∣ R := sq p ▸ dvd_trans (pow_dvd_pow p hlt) (Nat.ordProj_dvd R p)
    exact (Nat.prime_iff.mp hprime).not_isUnit (UniqueFactorizationMonoid.squarefree_radical p hdvd)
  exact le_antisymm hle hge

private lemma odd_radical_of_odd {n : ℕ} (hn : Odd n) :
    Odd (UniqueFactorizationMonoid.radical n) :=
  hn.of_dvd_nat UniqueFactorizationMonoid.radical_dvd_self

private lemma odd_of_not_two_dvd {n : ℕ} (h2 : ¬ 2 ∣ n) : Odd n :=
  Nat.not_even_iff_odd.mp fun he ↦ h2 (even_iff_two_dvd.mp he)

private lemma prime_ne_two_of_odd {n p : ℕ} (hn : Odd n) (hp : p ∈ n.primeFactors) : p ≠ 2 := by
  rintro rfl
  exact Nat.not_even_iff_odd.mpr hn (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors hp))

private lemma factorization_ne_zero_of_mem_primeFactors {n p : ℕ} (hp : p ∈ n.primeFactors) :
    n.factorization p ≠ 0 := by
  obtain ⟨hprime, hdvd, hn0⟩ := Nat.mem_primeFactors.mp hp
  have := (hprime.dvd_iff_one_le_factorization hn0).mp hdvd; omega

private lemma neg_one_ne_one_units {n : ℕ} (hn : 3 ≤ n) : (-1 : (ZMod n)ˣ) ≠ 1 := by
  intro h
  have hval : (-1 : ZMod n) = 1 := congr_arg Units.val h
  have h20 : (2 : ZMod n) = 0 := by
    calc (2 : ZMod n) = 1 + 1 := by ring
      _ = -1 + 1 := by nth_rw 1 [← hval]
      _ = 0 := neg_add_cancel 1
  have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 n).mp h20); omega

/-! ### Unit quadratic residues and quotient isomorphisms -/

/-- The subgroup $QR_n = \{a^2 \mid a \in (\mathbb{Z}/n\mathbb{Z})^\times\}$ of unit quadratic
residues modulo $n$, defined as the range of `sqHom n`. -/
def quadraticResidues (n : ℕ) : Subgroup (ZMod n)ˣ := (sqHom n).range

theorem quadraticResidues_def (n : ℕ) : quadraticResidues n = (sqHom n).range := by rfl

@[simp, grind =] theorem mem_quadraticResidues_iff {n : ℕ} {x : (ZMod n)ˣ} :
    x ∈ quadraticResidues n ↔ ∃ a : (ZMod n)ˣ, a ^ 2 = x := by simp [quadraticResidues_def]

/-- First isomorphism $(\mathbb{Z}/n\mathbb{Z})^\times / \sqrt{1}_n \simeq^* QR_n$ induced by
`sqHom n`. -/
noncomputable def unitsQuotientUnitSqrtOneEquiv (n : ℕ) :
    (ZMod n)ˣ ⧸ unitSqrtOne n ≃* quadraticResidues n :=
  (QuotientGroup.quotientMulEquivOfEq (unitSqrtOne_def n)).trans
    (QuotientGroup.quotientKerEquivRange (sqHom n))

@[simp] theorem coe_unitsQuotientUnitSqrtOneEquiv_mk {n : ℕ} (a : (ZMod n)ˣ) :
    (unitsQuotientUnitSqrtOneEquiv n (QuotientGroup.mk a) : (ZMod n)ˣ) = a ^ 2 := by
  exact sqHom_apply a

/-- First isomorphism $(\mathbb{Z}/n\mathbb{Z})^\times / \sqrt{1}_n^\# \simeq^*
QR_{\mathrm{rad}(n)}$ for $n \neq 0$, induced by reduction modulo $\mathrm{rad}(n)$ followed by
squaring. -/
noncomputable def unitsQuotientLiftedUnitSqrtOneEquiv (n : ℕ) [NeZero n] :
    (ZMod n)ˣ ⧸ liftedUnitSqrtOne n ≃*
      quadraticResidues (UniqueFactorizationMonoid.radical n) :=
  let φ : (ZMod n)ˣ →* quadraticResidues (UniqueFactorizationMonoid.radical n) :=
    (sqHom (UniqueFactorizationMonoid.radical n)).rangeRestrict.comp
      (ZMod.unitsMap UniqueFactorizationMonoid.radical_dvd_self)
  have hker : liftedUnitSqrtOne n = φ.ker := by
    ext a; rw [mem_liftedUnitSqrtOne_iff, MonoidHom.mem_ker, Subtype.ext_iff]
    change _ = 1 ↔ sqHom _ _ = 1; rw [sqHom_apply]
  have hsurj : Function.Surjective φ :=
    (sqHom (UniqueFactorizationMonoid.radical n)).rangeRestrict_surjective.comp
      (ZMod.unitsMap_surjective UniqueFactorizationMonoid.radical_dvd_self)
  (QuotientGroup.quotientMulEquivOfEq hker).trans
    (QuotientGroup.quotientKerEquivOfSurjective φ hsurj)

@[simp] theorem coe_unitsQuotientLiftedUnitSqrtOneEquiv_mk {n : ℕ} [NeZero n] (a : (ZMod n)ˣ) :
    (unitsQuotientLiftedUnitSqrtOneEquiv n (QuotientGroup.mk a) :
      (ZMod (UniqueFactorizationMonoid.radical n))ˣ) =
      (ZMod.unitsMap UniqueFactorizationMonoid.radical_dvd_self a) ^ 2 := by
  exact sqHom_apply _

/-- For every odd natural number $n$, $QR_n$ has cardinality $\varphi(n) / 2^{\omega(n)}$. -/
theorem natCard_quadraticResidues {n : ℕ} (hn : Odd n) :
    Nat.card (quadraticResidues n) = n.totient / 2 ^ n.primeFactors.card := by
  have : NeZero n := ⟨hn.pos.ne'⟩
  have hmul := Subgroup.card_mul_index (unitSqrtOne n)
  have hidx : (unitSqrtOne n).index = Nat.card (quadraticResidues n) :=
    (unitSqrtOne n).index_eq_card.trans (Nat.card_congr (unitsQuotientUnitSqrtOneEquiv n).toEquiv)
  have hcardG : Nat.card (ZMod n)ˣ = n.totient :=
    Nat.card_eq_fintype_card.trans (ZMod.card_units_eq_totient n)
  rw [hidx, natCard_unitSqrtOne hn, hcardG, mul_comm] at hmul
  rw [← hmul, Nat.mul_div_cancel _ (by positivity)]

/-- For every odd natural number $n$, $QR_{\mathrm{rad}(n)}$ has cardinality
$(\mathrm{rad}(n) \cdot \varphi(n)) / (n \cdot 2^{\omega(n)})$. -/
theorem natCard_quadraticResidues_radical {n : ℕ} (hn : Odd n) :
    Nat.card (quadraticResidues (UniqueFactorizationMonoid.radical n)) =
      (UniqueFactorizationMonoid.radical n * n.totient) / (n * 2 ^ n.primeFactors.card) := by
  set R := UniqueFactorizationMonoid.radical n
  have hRodd : Odd R := odd_radical_of_odd hn
  have : NeZero R := ⟨hRodd.pos.ne'⟩
  have hmul := Subgroup.card_mul_index (unitSqrtOne R)
  have hidx : (unitSqrtOne R).index = Nat.card (quadraticResidues R) := by
    rw [Subgroup.index_eq_card]; exact Nat.card_congr (unitsQuotientUnitSqrtOneEquiv R).toEquiv
  have hcardR : Nat.card (ZMod R)ˣ = R.totient := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  rw [hidx, natCard_unitSqrtOne hRodd, Nat.primeFactors_radical, hcardR, mul_comm] at hmul
  have hRdiv : R * (n / R) = n := Nat.mul_div_cancel' UniqueFactorizationMonoid.radical_dvd_self
  have hprod : R * n.totient = Nat.card (quadraticResidues R) * (n * 2 ^ n.primeFactors.card) := by
    calc R * n.totient
        = (R * (n / R)) * R.totient := by rw [totient_eq_div_radical_mul_totient_radical n]; ring
      _ = Nat.card (quadraticResidues R) * (n * 2 ^ n.primeFactors.card) := by
            rw [hRdiv, ← hmul]; ring
  rw [hprod, Nat.mul_div_cancel _ (Nat.mul_pos hn.pos (by positivity))]

/-! ### Square-cyclic numbers, square-primitive roots, and primary decomposition -/

/-- A positive integer $n$ is *square-cyclic* if $QR_n \le (\mathbb{Z}/n\mathbb{Z})^\times$ is
cyclic. -/
def IsSquareCyclic (n : ℕ) : Prop := 0 < n ∧ IsCyclic (quadraticResidues n)

theorem isSquareCyclic_def (n : ℕ) :
    IsSquareCyclic n = (0 < n ∧ IsCyclic (quadraticResidues n)) := by rfl

@[simp, grind =] theorem isSquareCyclic_iff {n : ℕ} :
    IsSquareCyclic n ↔ 0 < n ∧ IsCyclic (quadraticResidues n) := by rfl

/-- A unit $r \in (\mathbb{Z}/n\mathbb{Z})^\times$ is a *square-primitive root* modulo $n$ if $r^2$
generates $QR_n$. -/
def IsSquarePrimitiveRoot {n : ℕ} (r : (ZMod n)ˣ) : Prop :=
  Subgroup.zpowers (r ^ 2) = quadraticResidues n

theorem isSquarePrimitiveRoot_def {n : ℕ} (r : (ZMod n)ˣ) :
    IsSquarePrimitiveRoot r = (Subgroup.zpowers (r ^ 2) = quadraticResidues n) := by rfl

@[simp, grind =] theorem isSquarePrimitiveRoot_iff {n : ℕ} {r : (ZMod n)ˣ} :
    IsSquarePrimitiveRoot r ↔ Subgroup.zpowers (r ^ 2) = quadraticResidues n := by rfl

/-- For $n > 0$, $n$ admits a square-primitive root iff $n$ is square-cyclic. -/
theorem exists_isSquarePrimitiveRoot_iff_isSquareCyclic {n : ℕ} (hn : 0 < n) :
    (∃ r : (ZMod n)ˣ, IsSquarePrimitiveRoot r) ↔ IsSquareCyclic n := by
  rw [isSquareCyclic_iff, and_iff_right hn]
  refine ⟨fun ⟨r, hr⟩ ↦ ?_, fun hcyc ↦ ?_⟩
  · rw [isSquarePrimitiveRoot_iff] at hr; rw [← hr]; infer_instance
  · obtain ⟨⟨x, hx⟩, hgen⟩ := IsCyclic.exists_generator (α := quadraticResidues n)
    obtain ⟨r, rfl⟩ := mem_quadraticResidues_iff.mp hx
    refine ⟨r, isSquarePrimitiveRoot_iff.mpr (Subgroup.ext fun y ↦ ?_)⟩
    rw [Subgroup.mem_zpowers_iff]
    exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ (quadraticResidues n).zpow_mem hx k, fun hy ↦
      let ⟨k, hk⟩ := hgen ⟨y, hy⟩; ⟨k, congr_arg Subtype.val hk⟩⟩

/-- Primary CRT decomposition $QR_n \simeq^* \prod_{p \mid n} QR_{p^{\nu_p(n)}}$ for odd $n$. -/
noncomputable def quadraticResiduesPiEquiv {n : ℕ} (hn : Odd n) :
    quadraticResidues n ≃*
      ((p : n.primeFactors) → quadraticResidues (p.1 ^ n.factorization p.1)) := by
  let e := unitsEquivPi hn.pos.ne'
  refine
    { toFun := fun x p ↦ ⟨e x.1 p, ?_⟩
      invFun := fun y ↦ ⟨e.symm (fun p ↦ (y p).1), ?_⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ funext fun p ↦ Subtype.ext (congr_fun (e.apply_symm_apply _) p)
      map_mul' := fun x y ↦ funext fun p ↦ Subtype.ext (by simp) }
  · obtain ⟨a, ha⟩ := mem_quadraticResidues_iff.mp x.2
    have ha2 : (e a) ^ 2 = e x.1 := by rw [← map_pow, ha]
    exact mem_quadraticResidues_iff.mpr ⟨e a p, congr_fun ha2 p⟩
  · choose b hb using fun p ↦ mem_quadraticResidues_iff.mp (y p).2
    refine mem_quadraticResidues_iff.mpr ⟨e.symm b, ?_⟩
    rw [← map_pow]; congr 1; exact funext hb

@[simp] theorem coe_quadraticResiduesPiEquiv_apply {n : ℕ} (hn : Odd n) (x : quadraticResidues n)
    (p : n.primeFactors) :
    (quadraticResiduesPiEquiv hn x p : (ZMod (p.1 ^ n.factorization p.1))ˣ) =
      ZMod.unitsMap (Nat.ordProj_dvd n p.1) x.1 := by
  exact unitsEquivPi_apply hn.pos.ne' x.1 p

private lemma isCyclic_pi_finset_iff {α : Type*} (G : α → Type*) [∀ a, Group (G a)]
    (hcyc : ∀ a, IsCyclic (G a)) (s : Finset α) :
    IsCyclic ((x : ↥s) → G x.1) ↔
      (s : Set α).Pairwise (fun a b ↦ (Nat.card (G a)).Coprime (Nat.card (G b))) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.coe_empty, Set.pairwise_empty, iff_true]; infer_instance
  | @insert a t hat ih =>
    let equiv : ((x : ↥(insert a t)) → G x.1) ≃* G a × ((x : ↥t) → G x.1) :=
      { toFun := fun f ↦ (f ⟨a, Finset.mem_insert_self a t⟩,
          fun x ↦ f ⟨x.1, Finset.mem_insert_of_mem x.2⟩)
        invFun := fun p x ↦ if h : x.1 = a then cast (congr_arg G h.symm) p.1
          else p.2 ⟨x.1, Finset.mem_of_mem_insert_of_ne x.2 h⟩
        left_inv := fun f ↦ funext fun ⟨x, hx⟩ ↦ by
          dsimp; split_ifs with h; · subst h; rfl
          rfl
        right_inv := fun ⟨g, f⟩ ↦ Prod.ext (by simp)
          (funext fun x ↦ by simp [show x.1 ≠ a from fun h ↦ hat (h ▸ x.2)])
        map_mul' := fun _ _ ↦ rfl }
    have : Std.Symm (fun x y : α ↦ (Nat.card (G x)).Coprime (Nat.card (G y))) :=
      ⟨fun _ _ h ↦ h.symm⟩
    rw [equiv.isCyclic, Group.isCyclic_prod_iff, and_iff_right (hcyc a), ih, Finset.coe_insert,
      Set.pairwise_insert_of_symm, Nat.card_pi, Nat.coprime_prod_right_iff]
    exact ⟨fun ⟨ht, hcop⟩ ↦ ⟨ht, fun b hb _ ↦ hcop ⟨b, hb⟩ (Finset.mem_univ _)⟩,
      fun ⟨ht, hcop⟩ ↦ ⟨ht, fun ⟨b, hb⟩ _ ↦ hcop b hb fun hba ↦ hat (hba ▸ hb)⟩⟩

/-- An odd integer $n$ is square-cyclic iff the prime-power half-totients
$\varphi(p^{\nu_p(n)}) / 2$ are pairwise coprime across all prime factors $p$ of $n$. -/
theorem isSquareCyclic_iff_pairwise_coprime {n : ℕ} (hn : Odd n) :
    IsSquareCyclic n ↔
      (n.primeFactors : Set ℕ).Pairwise (fun p q ↦
        Nat.Coprime ((p ^ n.factorization p).totient / 2)
          ((q ^ n.factorization q).totient / 2)) := by
  rw [isSquareCyclic_iff, and_iff_right hn.pos, (quadraticResiduesPiEquiv hn).isCyclic]
  let G : n.primeFactors → Type := fun p ↦ quadraticResidues (p.1 ^ n.factorization p.1)
  have hC : ∀ p : n.primeFactors, IsCyclic (G p) := fun p ↦ by
    have : IsCyclic (ZMod (p.1 ^ n.factorization p.1))ˣ :=
      ZMod.isCyclic_units_of_prime_pow p.1 (Nat.prime_of_mem_primeFactors p.2)
        (prime_ne_two_of_odd hn p.2) (n.factorization p.1)
    exact Subgroup.isCyclic _
  let equivU : ((p : n.primeFactors) → G p) ≃*
      ((x : ↥(Finset.univ : Finset n.primeFactors)) → G x.1) :=
    { toFun := fun f x ↦ f x.1, invFun := fun f p ↦ f ⟨p, Finset.mem_univ p⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl }
  rw [equivU.isCyclic, isCyclic_pi_finset_iff G hC Finset.univ]
  have hcard : ∀ p : n.primeFactors,
      Nat.card (G p) = (p.1 ^ n.factorization p.1).totient / 2 := fun ⟨p, hp⟩ ↦ by
    dsimp [G]
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    obtain ⟨k, hk⟩ :=
      Nat.exists_eq_succ_of_ne_zero (factorization_ne_zero_of_mem_primeFactors hp)
    rw [natCard_quadraticResidues (hn.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)).pow, hk,
      Nat.primeFactors_pow_succ, hprime.primeFactors, Finset.card_singleton, pow_one]
  refine ⟨fun h p hp q hq hpq ↦ ?_, fun h ⟨p, hp⟩ _ ⟨q, hq⟩ _ hpq ↦ ?_⟩
  · let p' : n.primeFactors := ⟨p, hp⟩
    let q' : n.primeFactors := ⟨q, hq⟩
    have h' := h (Finset.mem_coe.mpr (Finset.mem_univ p'))
      (Finset.mem_coe.mpr (Finset.mem_univ q')) fun heq ↦ hpq (congr_arg Subtype.val heq)
    dsimp only at h'; rwa [hcard p', hcard q'] at h'
  · dsimp only; rw [hcard ⟨p, hp⟩, hcard ⟨q, hq⟩]
    exact h hp hq (Subtype.coe_ne_coe.mpr hpq)

/-- For an odd integer $n$, $\mathrm{rad}(n)$ is square-cyclic iff the half-totients
$(p - 1) / 2$ are pairwise coprime across all prime factors $p$ of $n$. -/
theorem isSquareCyclic_radical_iff_pairwise_coprime {n : ℕ} (hn : Odd n) :
    IsSquareCyclic (UniqueFactorizationMonoid.radical n) ↔
      (n.primeFactors : Set ℕ).Pairwise (fun p q ↦
        Nat.Coprime ((p - 1) / 2) ((q - 1) / 2)) := by
  set R := UniqueFactorizationMonoid.radical n
  have hRodd : Odd R := hn.of_dvd_nat UniqueFactorizationMonoid.radical_dvd_self
  rw [isSquareCyclic_iff_pairwise_coprime hRodd, Nat.primeFactors_radical]
  have hfac : ∀ {p : ℕ}, p ∈ n.primeFactors → (p ^ R.factorization p).totient = p - 1 :=
    fun {p} hp ↦ by
      rw [radical_factorization_eq_one hp, pow_one,
        Nat.totient_prime (Nat.prime_of_mem_primeFactors hp)]
  refine ⟨fun h p hp q hq hpq ↦ ?_, fun h p hp q hq hpq ↦ ?_⟩
  · have h' := h hp hq hpq; dsimp only at h'; rwa [hfac hp, hfac hq] at h'
  · dsimp only; rw [hfac hp, hfac hq]; exact h hp hq hpq

/-! ### Characterization of $-1 \in QR_n$ and panmagic square orders mod $\mathrm{rad}(n)$ -/

private lemma unitsMap_neg_one {d n : ℕ} (hd : d ∣ n) :
    ZMod.unitsMap hd (-1 : (ZMod n)ˣ) = -1 := by ext; simp [ZMod.unitsMap_def]

private lemma neg_one_mem_quadraticResidues_prime_pow_iff {p α : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hα : α ≠ 0) :
    (-1 : (ZMod (p ^ α))ˣ) ∈ quadraticResidues (p ^ α) ↔ p % 4 = 1 := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  refine ⟨fun h ↦ ?_, fun hmod ↦ ?_⟩
  · obtain ⟨a, ha⟩ := mem_quadraticResidues_iff.mp h
    let b : (ZMod p)ˣ := ZMod.unitsMap (dvd_pow_self p hα) a
    have hb2 : b ^ 2 = -1 := by dsimp [b]; rw [← map_pow, ha, unitsMap_neg_one]
    have hb4 : b ^ 4 = 1 := by rw [show 4 = 2 * 2 from rfl, pow_mul, hb2]; simp
    have hne1 : b ^ 2 ≠ 1 := hb2 ▸ neg_one_ne_one_units hp3
    have hord : orderOf b = 4 := by
      have hdvd : orderOf b ∣ 4 := orderOf_dvd_of_pow_eq_one hb4
      have hndvd : ¬ orderOf b ∣ 2 := fun h2 ↦ hne1 (orderOf_dvd_iff_pow_eq_one.mp h2)
      have hle : orderOf b ≤ 4 := Nat.le_of_dvd (by decide) hdvd
      interval_cases orderOf b <;> simp_all
    have : NeZero p := ⟨hp.ne_zero⟩
    have hdvd_card : 4 ∣ p - 1 := by
      rw [← Nat.totient_prime hp, ← ZMod.card_units_eq_totient, ← Nat.card_eq_fintype_card, ← hord]
      exact orderOf_dvd_natCard b
    omega
  · obtain ⟨g, hg⟩ :=
      isCyclic_iff_exists_orderOf_eq_natCard.mp (ZMod.isCyclic_units_of_prime_pow p hp hp2 α)
    have : NeZero (p ^ α) := ⟨pow_ne_zero α hp.ne_zero⟩
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime_pow hp (Nat.pos_of_ne_zero hα)] at hg
    obtain ⟨m, hm⟩ : 4 ∣ orderOf g := hg ▸ dvd_mul_of_dvd_right (by omega : 4 ∣ p - 1) _
    have hm_pos : 0 < m := by have := orderOf_pos g; omega
    set a := g ^ m
    have ha4 : (a ^ 2) ^ 2 = 1 := by
      rw [← pow_mul g m 2, ← pow_mul g (m * 2) 2, show m * 2 * 2 = 4 * m by ring, ← hm]
      exact pow_orderOf_eq_one g
    have ha2_ne1 : a ^ 2 ≠ 1 := fun h1 ↦ by
      have hdvd := orderOf_dvd_of_pow_eq_one (by rw [mul_comm, pow_mul]; exact h1 : g ^ (2 * m) = 1)
      have := Nat.le_of_dvd (by omega) (hm ▸ hdvd); omega
    exact ((mem_unitSqrtOne_prime_pow_iff hp hp2).mp (mem_unitSqrtOne_iff.mpr ha4)).elim
      (fun h1 ↦ (ha2_ne1 h1).elim) fun hneg1 ↦ mem_quadraticResidues_iff.mpr ⟨a, hneg1⟩

/-- For odd $n$, $-1 \in QR_n$ iff $p \equiv 1 \pmod 4$ for every prime factor $p$ of $n$. -/
theorem neg_one_mem_quadraticResidues_iff {n : ℕ} (hn : Odd n) :
    (-1 : (ZMod n)ˣ) ∈ quadraticResidues n ↔ ∀ p ∈ n.primeFactors, p % 4 = 1 := by
  let e := unitsEquivPi hn.pos.ne'
  rw [mem_quadraticResidues_iff]
  refine ⟨fun ⟨a, ha⟩ p hp ↦ ?_, fun hall ↦ ?_⟩
  · exact (neg_one_mem_quadraticResidues_prime_pow_iff (Nat.prime_of_mem_primeFactors hp)
      (prime_ne_two_of_odd hn hp) (factorization_ne_zero_of_mem_primeFactors hp)).mp
      (mem_quadraticResidues_iff.mpr
        ⟨ZMod.unitsMap (Nat.ordProj_dvd n p) a, by rw [← map_pow, ha, unitsMap_neg_one]⟩)
  · choose b hb using fun p : n.primeFactors ↦ mem_quadraticResidues_iff.mp
      ((neg_one_mem_quadraticResidues_prime_pow_iff (Nat.prime_of_mem_primeFactors p.2)
        (prime_ne_two_of_odd hn p.2) (factorization_ne_zero_of_mem_primeFactors p.2)).mpr
        (hall p.1 p.2))
    refine ⟨e.symm b, e.injective ?_⟩
    rw [map_pow, e.apply_symm_apply]; ext p
    rw [Pi.pow_apply, hb p, unitsEquivPi_apply hn.pos.ne', unitsMap_neg_one]

/-- For odd $n$, $-1 \in QR_{\mathrm{rad}(n)}$ iff $-1 \in QR_n$. -/
theorem neg_one_mem_quadraticResidues_radical_iff {n : ℕ} (hn : Odd n) :
    (-1 : (ZMod (UniqueFactorizationMonoid.radical n))ˣ) ∈
      quadraticResidues (UniqueFactorizationMonoid.radical n) ↔
      (-1 : (ZMod n)ˣ) ∈ quadraticResidues n := by
  rw [neg_one_mem_quadraticResidues_iff (odd_radical_of_odd hn), Nat.primeFactors_radical,
    neg_one_mem_quadraticResidues_iff hn]

/-- For odd $n$, $-1 \in QR_n$ iff every prime factor of $n$ has the form $4k + 1$. -/
theorem neg_one_mem_quadraticResidues_iff_exists_four_mul_add_one {n : ℕ} (hn : Odd n) :
    (-1 : (ZMod n)ˣ) ∈ quadraticResidues n ↔ ∀ p ∈ n.primeFactors, ∃ k, p = 4 * k + 1 := by
  rw [neg_one_mem_quadraticResidues_iff hn]
  exact ⟨fun h p hp ↦ ⟨p / 4, by have := h p hp; omega⟩,
    fun h p hp ↦ by obtain ⟨k, rfl⟩ := h p hp; omega⟩

/-- For odd $n$, $-1 \in QR_{\mathrm{rad}(n)}$ iff every prime factor $p$ of $n$ satisfies
$p = 4k + 1$. -/
theorem neg_one_mem_quadraticResidues_radical_iff_exists_four_mul_add_one {n : ℕ} (hn : Odd n) :
    (-1 : (ZMod (UniqueFactorizationMonoid.radical n))ˣ) ∈
      quadraticResidues (UniqueFactorizationMonoid.radical n) ↔
      ∀ p ∈ n.primeFactors, ∃ k, p = 4 * k + 1 := by
  rw [neg_one_mem_quadraticResidues_radical_iff hn,
    neg_one_mem_quadraticResidues_iff_exists_four_mul_add_one hn]

private lemma gcd_lcm_distrib_left (a b c : ℕ) :
    Nat.gcd a (Nat.lcm b c) = Nat.lcm (Nat.gcd a b) (Nat.gcd a c) := by
  rcases eq_or_ne a 0 with rfl | ha; · simp
  rcases eq_or_ne b 0 with rfl | hb; · simp [Nat.lcm_eq_left (Nat.gcd_dvd_left a c)]
  rcases eq_or_ne c 0 with rfl | hc; · simp [Nat.lcm_eq_right (Nat.gcd_dvd_left a b)]
  apply Nat.eq_of_factorization_eq (Nat.gcd_ne_zero_left ha)
    (Nat.lcm_ne_zero (Nat.gcd_ne_zero_left ha) (Nat.gcd_ne_zero_left ha))
  intro p
  simp [Nat.factorization_gcd ha (Nat.lcm_ne_zero hb hc), Nat.factorization_lcm hb hc,
    Nat.factorization_lcm (Nat.gcd_ne_zero_left ha) (Nat.gcd_ne_zero_left ha),
    Nat.factorization_gcd ha hb, Nat.factorization_gcd ha hc, min_max_distrib_left]

private lemma gcd_finset_lcm {α : Type*} (s : Finset α) (h : ℕ) (f : α → ℕ) :
    Nat.gcd h (s.lcm f) = s.lcm (fun i ↦ Nat.gcd h (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t _ ih =>
    rw [Finset.lcm_insert, Finset.lcm_insert]
    change Nat.gcd h (Nat.lcm (f a) (t.lcm f)) = Nat.lcm (Nat.gcd h (f a)) (t.lcm _)
    rw [gcd_lcm_distrib_left, ih]

private lemma orderOf_pi {ι : Type*} [Fintype ι] {G : ι → Type*} [∀ i, Group (G i)]
    (x : (i : ι) → G i) :
    orderOf x = Finset.univ.lcm (fun i ↦ orderOf (x i)) := by
  refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one (funext fun i ↦ ?_))
    (Finset.lcm_dvd fun i _ ↦ orderOf_dvd_iff_pow_eq_one.mpr (congr_fun (pow_orderOf_eq_one x) i))
  rw [Pi.pow_apply, Pi.one_apply, ← orderOf_dvd_iff_pow_eq_one]
  exact Finset.dvd_lcm (Finset.mem_univ i)

private lemma exists_unit_prime_orderOf_sq_eq {p d : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hd : d ∣ (p - 1) / 2) (hd1 : d ≠ 1) :
    ∃ c : (ZMod p)ˣ, c ^ 2 ≠ 1 ∧ orderOf (c ^ 2) = d := by
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hcard : Nat.card (quadraticResidues p) = (p - 1) / 2 := by
    rw [natCard_quadraticResidues hp_odd, hp.primeFactors, Finset.card_singleton, pow_one,
      Nat.totient_prime hp]
  have hcyc : IsCyclic (quadraticResidues p) := by
    have : IsCyclic (ZMod p)ˣ := ZMod.isCyclic_units_prime hp
    exact Subgroup.isCyclic _
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp hcyc
  rw [hcard] at hg
  set y : quadraticResidues p := g ^ (orderOf g / d)
  have hy_ord : orderOf (y : (ZMod p)ˣ) = d := by
    rw [Subgroup.orderOf_coe]; exact orderOf_pow_orderOf_div (by omega) (hg ▸ hd)
  obtain ⟨c, hc⟩ := mem_quadraticResidues_iff.mp y.2
  exact ⟨c, by rw [hc, ne_eq, ← orderOf_eq_one_iff, hy_ord]; exact hd1, by rwa [hc]⟩

/-- When $2 \nmid n$ and $3 \nmid n$, $h$ equals $\mathrm{ord}_{\mathrm{rad}(n)}(a^2)$ for some
panmagic unit $a \in (\mathbb{Z}/n\mathbb{Z})^\times$ iff
$h \mid \mathrm{lcm}_{p \mid n}((p - 1)/2)$ and $\gcd(h, (p - 1)/2) \neq 1$ for all $p \mid n$. -/
theorem exists_isUnit_sq_sub_one_orderOf_sq_radical_iff {n : ℕ} (h2 : ¬ 2 ∣ n) (h3 : ¬ 3 ∣ n)
    (h : ℕ) :
    (∃ a : (ZMod n)ˣ, IsUnit ((a : ZMod n) ^ 2 - 1) ∧
      orderOf ((ZMod.unitsMap UniqueFactorizationMonoid.radical_dvd_self a) ^ 2) = h) ↔
      h ∣ n.primeFactors.lcm (fun p ↦ (p - 1) / 2) ∧
        ∀ p ∈ n.primeFactors, ¬ h.Coprime ((p - 1) / 2) := by
  have hn_odd : Odd n := odd_of_not_two_dvd h2
  have : NeZero n := ⟨hn_odd.pos.ne'⟩
  set R := UniqueFactorizationMonoid.radical n
  have hR0 : R ≠ 0 := UniqueFactorizationMonoid.radical_ne_zero
  have : NeZero R := ⟨hR0⟩
  have hpf_eq : R.primeFactors = n.primeFactors := Nat.primeFactors_radical n
  have hR_fac : ∀ p : R.primeFactors, R.factorization p.1 = 1 :=
    fun p ↦ radical_factorization_eq_one (hpf_eq ▸ p.2)
  let eR : (ZMod R)ˣ ≃* ((p : n.primeFactors) → (ZMod p.1)ˣ) :=
    (unitsEquivPi hR0).trans
      { toFun := fun f p ↦ ZMod.unitsMap
          (by rw [hR_fac ⟨p.1, hpf_eq.symm ▸ p.2⟩, pow_one]) (f ⟨p.1, hpf_eq.symm ▸ p.2⟩)
        invFun := fun g q ↦ ZMod.unitsMap (by rw [hR_fac q, pow_one]) (g ⟨q.1, hpf_eq ▸ q.2⟩)
        left_inv := fun f ↦ funext fun q ↦ by
          dsimp
          rw [← MonoidHom.comp_apply, ZMod.unitsMap_comp, ZMod.unitsMap_self, MonoidHom.id_apply]
        right_inv := fun g ↦ funext fun p ↦ by
          dsimp
          rw [← MonoidHom.comp_apply, ZMod.unitsMap_comp, ZMod.unitsMap_self, MonoidHom.id_apply]
        map_mul' := fun _ _ ↦ funext fun _ ↦ map_mul _ _ _ }
  have heR_apply : ∀ (b : (ZMod R)ˣ) (p : n.primeFactors),
      eR b p = ZMod.unitsMap (Nat.dvd_of_mem_primeFactors (hpf_eq.symm ▸ p.2)) b := fun b p ↦ by
    dsimp [eR]; rw [unitsEquivPi_apply hR0, ← MonoidHom.comp_apply, ZMod.unitsMap_comp]
  refine ⟨?_, ?_⟩
  · rintro ⟨a, ha_pan, ha_ord⟩
    rw [isUnit_sq_sub_one_iff_forall_primeFactors] at ha_pan
    set b := ZMod.unitsMap UniqueFactorizationMonoid.radical_dvd_self a
    have hlcm_eq : (Finset.univ : Finset n.primeFactors).lcm
        (fun p ↦ orderOf ((eR b p) ^ 2)) = h := by
      have hb_ord : orderOf (eR (b ^ 2)) = h := by rwa [mulEquiv_orderOf_eq]
      rw [orderOf_pi] at hb_ord; simpa [map_pow] using hb_ord
    have hp_dvd : ∀ p : n.primeFactors, orderOf ((eR b p) ^ 2) ∣ (p.1 - 1) / 2 := fun ⟨p, hp⟩ ↦ by
      have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp_odd : Odd p := hn_odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
      let x : quadraticResidues p :=
        ⟨(eR b ⟨p, hp⟩) ^ 2, mem_quadraticResidues_iff.mpr ⟨eR b ⟨p, hp⟩, rfl⟩⟩
      have hcard : Nat.card (quadraticResidues p) = (p - 1) / 2 := by
        rw [natCard_quadraticResidues hp_odd, hprime.primeFactors, Finset.card_singleton, pow_one,
          Nat.totient_prime hprime]
      change orderOf (x : (ZMod p)ˣ) ∣ (p - 1) / 2
      rw [← hcard, Subgroup.orderOf_coe x]; exact orderOf_dvd_natCard x
    have hp_ne1 : ∀ p : n.primeFactors, orderOf ((eR b p) ^ 2) ≠ 1 := by
      rintro ⟨p, hp⟩ h1
      have hval := congr_arg (fun u : (ZMod p)ˣ ↦ (u : ZMod p)) (orderOf_eq_one_iff.mp h1)
      rw [heR_apply b ⟨p, hp⟩, ← map_pow] at hval; dsimp [b] at hval
      rw [← map_pow, ← MonoidHom.comp_apply, ZMod.unitsMap_comp, map_pow, Units.val_pow_eq_pow_val,
        coe_unitsMap_eq_val_cast] at hval
      exact ha_pan p hp hval
    refine ⟨hlcm_eq ▸ Finset.lcm_dvd fun p _ ↦ dvd_trans (hp_dvd p) (Finset.dvd_lcm p.2), ?_⟩
    intro p hp hcop
    let p_sub : n.primeFactors := ⟨p, hp⟩
    have hd1 : orderOf ((eR b p_sub) ^ 2) ∣ h :=
      hlcm_eq ▸ Finset.dvd_lcm (Finset.mem_univ p_sub)
    exact hp_ne1 p_sub (Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hd1 (hp_dvd p_sub)))
  · rintro ⟨hdvd_lcm, hnot_cop⟩
    set d : ℕ → ℕ := fun p ↦ Nat.gcd h ((p - 1) / 2)
    have hlcm_d : n.primeFactors.lcm d = h := by
      dsimp [d]; rw [← gcd_finset_lcm, Nat.gcd_eq_left hdvd_lcm]
    have hex_unit : ∀ p : n.primeFactors,
        ∃ c : (ZMod p.1)ˣ, c ^ 2 ≠ 1 ∧ orderOf (c ^ 2) = d p.1 := fun ⟨p, hp⟩ ↦ by
      have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hdvd_n : p ∣ n := Nat.dvd_of_mem_primeFactors hp
      have hp5 : 5 ≤ p := by
        have := hprime.two_le
        rcases eq_or_ne p 2 with rfl | _; · exact (h2 hdvd_n).elim
        rcases eq_or_ne p 3 with rfl | _; · exact (h3 hdvd_n).elim
        rcases eq_or_ne p 4 with rfl | _; · exact absurd hprime (by decide)
        omega
      exact exists_unit_prime_orderOf_sq_eq hprime hp5 (Nat.gcd_dvd_right _ _) (hnot_cop p hp)
    choose c hc_ne1 hc_ord using hex_unit
    let b : (ZMod R)ˣ := eR.symm c
    obtain ⟨a, ha_b⟩ :=
      ZMod.unitsMap_surjective (UniqueFactorizationMonoid.radical_dvd_self (a := n)) b
    refine ⟨a, ?_, ?_⟩
    · rw [isUnit_sq_sub_one_iff_forall_primeFactors]
      intro p hp hsq1
      have hpR : p ∣ R := Nat.dvd_of_mem_primeFactors (hpf_eq.symm ▸ hp)
      have hc_eq : ZMod.unitsMap (Nat.dvd_of_mem_primeFactors hp) a = c ⟨p, hp⟩ := by
        calc ZMod.unitsMap (Nat.dvd_of_mem_primeFactors hp) a
            = ZMod.unitsMap hpR b := by rw [← ha_b, ← MonoidHom.comp_apply, ZMod.unitsMap_comp]
          _ = c ⟨p, hp⟩ := by rw [← heR_apply b ⟨p, hp⟩]; exact congr_fun (eR.apply_symm_apply c) _
      refine hc_ne1 ⟨p, hp⟩ (Units.ext ?_)
      rw [Units.val_pow_eq_pow_val, ← hc_eq, coe_unitsMap_eq_val_cast, hsq1, Units.val_one]
    · rw [ha_b, ← mulEquiv_orderOf_eq eR, map_pow, eR.apply_symm_apply, orderOf_pi]
      calc (Finset.univ : Finset n.primeFactors).lcm (fun p ↦ orderOf ((c ^ 2) p))
          = (Finset.univ : Finset n.primeFactors).lcm (fun p ↦ d p.1) :=
              Finset.lcm_congr rfl fun p _ ↦ by rw [Pi.pow_apply, hc_ord p]
        _ = n.primeFactors.lcm d := Nat.dvd_antisymm
              (Finset.lcm_dvd fun p _ ↦ Finset.dvd_lcm p.2)
              (Finset.lcm_dvd fun p hp ↦
                Finset.dvd_lcm (Finset.mem_univ (⟨p, hp⟩ : n.primeFactors)))
        _ = h := hlcm_d

end Papers.arxiv_2606_23735
