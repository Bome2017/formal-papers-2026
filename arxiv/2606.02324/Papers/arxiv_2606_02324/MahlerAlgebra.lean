module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Cao Minh, Nguyen Vu Hoang Minh, Dung
   Nguyen, Tung T. Nguyen, Nguyen Duy Tan, Duong Tran, "Cyclotomic factors of rational necklace
   functions", arXiv:2606.02324 (v1), https://arxiv.org/abs/2606.02324. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.Algebra.MonoidAlgebra.Support
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# Mahler Algebras, Modular Projections, and Möbius–Mahler Operators

This module establishes the foundational monoid and monoid-algebra carriers and operators for
`arXiv:2606.02324v1`:

1. **Mahler algebras and modular projections**: the odd integer submonoid `oddIntSubmonoid`
   ($\mathbb{Z}^{\mathrm{odd}} \subseteq \mathbb{Z}$), the positive Mahler algebra
   $\Psi = \mathbb{Z}[\mathbb{N}^\circ]$ (`MonoidAlgebra ℤ ℕ+`), the full Mahler algebra
   $R = \mathbb{Z}[\mathbb{Z}^\circ]$ (`MonoidAlgebra ℤ ℤ⁰`), the canonical embedding
   `posToMahler`, the modular reduction homomorphisms `mahlerModHom` and `posMahlerModHom`, and the
   augmentation `posAugmentation`.
2. **Möbius–Mahler elements $\varphi_n$ and $\psi_n$**: `posPhi`, `posPsi`, `mahlerPhi`, and
   `mahlerPsi`, their coprime multiplicativity, prime-factor product
   $\psi_n = \prod_{p \mid n} (1 - [p])$, squarefree relation $\psi_n = \mu(n)\varphi_n$, and
   augmentation vanishing for $n > 1$.

## Main declarations

- `Papers.«arxiv-2606.02324».oddIntSubmonoid`
- `Papers.«arxiv-2606.02324».posToMahler`, `Papers.«arxiv-2606.02324».mahlerModHom`,
  `Papers.«arxiv-2606.02324».posMahlerModHom`, `Papers.«arxiv-2606.02324».posAugmentation`
- `Papers.«arxiv-2606.02324».posPhi`, `Papers.«arxiv-2606.02324».posPsi`,
  `Papers.«arxiv-2606.02324».mahlerPhi`, `Papers.«arxiv-2606.02324».mahlerPsi`

## Source correspondence

- `REU2025_arxiv.tex` (`arXiv:2606.02324v1`):
  - Section 2.1 (lines 309–344): `posToMahler`, `mahlerModHom`, `posMahlerModHom`, `posPhi`,
    `posPsi`, `mahlerPhi`, `mahlerPsi`, `mahlerPsi_eq_moebius_smul_mahlerPhi_of_squarefree`,
    `mahlerPsi_eq_prod_primeFactors_of_squarefree`.
  - Definition (`REU2025_arxiv.tex`:415–419): `monoidAlgebra_eq_sum_support`.
  - Section 3 Definition (`REU2025_arxiv.tex`:944–946) & Appendix (`REU2025_arxiv.tex`:1719):
    `oddIntSubmonoid`, `posAugmentation`.
-/

public section

namespace Papers.arxiv_2606_02324

open scoped ArithmeticFunction.Moebius nonZeroDivisors


/-- The multiplicative submonoid $\mathbb{Z}^{\mathrm{odd}} \subseteq \mathbb{Z}$ of odd
integers. -/
def oddIntSubmonoid : Submonoid ℤ where
  carrier := {m : ℤ | Odd m}
  mul_mem' ha hb := ha.mul hb
  one_mem' := odd_one

theorem oddIntSubmonoid_def :
    oddIntSubmonoid =
      { carrier := {m : ℤ | Odd m}, mul_mem' := fun ha hb ↦ ha.mul hb, one_mem' := odd_one } := by
  rfl

@[simp, grind =]
theorem mem_oddIntSubmonoid_iff {m : ℤ} : m ∈ oddIntSubmonoid ↔ Odd m := Iff.rfl

theorem oddIntSubmonoid_coe_odd (m : oddIntSubmonoid) : Odd (m : ℤ) := m.2

theorem oddIntSubmonoid_coe_ne_zero (m : oddIntSubmonoid) : (m : ℤ) ≠ 0 := by
  rintro h
  obtain ⟨k, hk⟩ := m.2
  omega

/-- Canonical injective monoid homomorphism $\mathbb{N}^\circ \hookrightarrow \mathbb{Z}^\circ$
sending $m \in \mathbb{N}_+$ to $(m : \mathbb{Z}) \in \mathbb{Z}^\circ$. -/
def pnatToNonZeroInt : ℕ+ →* ℤ⁰ where
  toFun m := ⟨(m : ℤ), mem_nonZeroDivisors_of_ne_zero (Int.natCast_ne_zero.mpr m.ne_zero)⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp)

@[simp, grind =]
theorem coe_pnatToNonZeroInt (m : ℕ+) : (pnatToNonZeroInt m : ℤ) = (m : ℕ) := by rfl

theorem pnatToNonZeroInt_injective : Function.Injective pnatToNonZeroInt := by
  intro a b h
  exact PNat.eq (Int.ofNat.inj (congrArg Subtype.val h))

/-- Canonical subring embedding $\mathbb{Z}[\mathbb{N}^\circ] \hookrightarrow
\mathbb{Z}[\mathbb{Z}^\circ]$ from the positive Mahler algebra into the full Mahler algebra. -/
noncomputable def posToMahler : MonoidAlgebra ℤ ℕ+ →+* MonoidAlgebra ℤ ℤ⁰ :=
  MonoidAlgebra.mapDomainRingHom ℤ pnatToNonZeroInt

theorem posToMahler_def :
    posToMahler = MonoidAlgebra.mapDomainRingHom ℤ pnatToNonZeroInt := by rfl

@[simp, grind =]
theorem posToMahler_single (m : ℕ+) (c : ℤ) :
    posToMahler (MonoidAlgebra.single m c) = MonoidAlgebra.single (pnatToNonZeroInt m) c := by
  simp [posToMahler]

theorem posToMahler_injective : Function.Injective posToMahler :=
  MonoidAlgebra.mapDomain_injective pnatToNonZeroInt_injective

@[simp]
theorem coeff_posToMahler_pnat (α : MonoidAlgebra ℤ ℕ+) (m : ℕ+) :
    (posToMahler α).coeff (pnatToNonZeroInt m) = α.coeff m := by
  change (Finsupp.mapDomain pnatToNonZeroInt α.coeff) (pnatToNonZeroInt m) = α.coeff m
  exact Finsupp.mapDomain_apply_of_injective pnatToNonZeroInt_injective α.coeff m

/-- Canonical multiplicative monoid homomorphism
$\mathbb{Z}^\circ \to (\mathbb{Z}/d\mathbb{Z})^\circ$ reducing a nonzero integer modulo $d$. -/
def nonZeroIntToZMod (d : ℕ) : ℤ⁰ →* ZMod d where
  toFun m := ((m : ℤ) : ZMod d)
  map_one' := by simp
  map_mul' a b := by simp

@[simp, grind =]
theorem nonZeroIntToZMod_apply (d : ℕ) (m : ℤ⁰) :
    nonZeroIntToZMod d m = ((m : ℤ) : ZMod d) := by rfl

theorem nonZeroIntToZMod_surjective {d : ℕ} (hd : 0 < d) :
    Function.Surjective (nonZeroIntToZMod d) := by
  have : NeZero d := ⟨hd.ne'⟩
  intro r
  by_cases hr : r = 0
  · refine ⟨⟨(d : ℤ), mem_nonZeroDivisors_of_ne_zero (by positivity)⟩, ?_⟩
    simp [hr]
  · have hval : 0 < r.val := Nat.pos_of_ne_zero fun h ↦ hr ((ZMod.val_eq_zero r).mp h)
    refine ⟨⟨(r.val : ℤ), mem_nonZeroDivisors_of_ne_zero (by positivity)⟩, ?_⟩
    simp

/-- Modular reduction ring homomorphism $\phi_d : \mathbb{Z}[\mathbb{Z}^\circ] \to
\mathbb{Z}[(\mathbb{Z}/d\mathbb{Z})^\circ]$ induced by $m \mapsto m \bmod d$. -/
noncomputable def mahlerModHom (d : ℕ) : MonoidAlgebra ℤ ℤ⁰ →+* MonoidAlgebra ℤ (ZMod d) :=
  MonoidAlgebra.mapDomainRingHom ℤ (nonZeroIntToZMod d)

theorem mahlerModHom_def (d : ℕ) :
    mahlerModHom d = MonoidAlgebra.mapDomainRingHom ℤ (nonZeroIntToZMod d) := by rfl

@[simp, grind =]
theorem mahlerModHom_single (d : ℕ) (m : ℤ⁰) (c : ℤ) :
    mahlerModHom d (MonoidAlgebra.single m c) =
      MonoidAlgebra.single ((m : ℤ) : ZMod d) c := by
  simp [mahlerModHom]

/-- Canonical basis expansion $\alpha = \sum_{m \in \mathrm{Supp}(\alpha)} \alpha(m)\,[m]$ in an
integral monoid algebra $\mathbb{Z}[G]$. -/
theorem monoidAlgebra_eq_sum_support {G : Type*} (α : MonoidAlgebra ℤ G) :
    α = ∑ m ∈ α.coeff.support, MonoidAlgebra.single m (α.coeff m) := by
  simpa [Finsupp.sum] using (MonoidAlgebra.sum_coeff_single α).symm

theorem coeff_finset_sum {G ι : Type*} (s : Finset ι) (f : ι → MonoidAlgebra ℤ G) (k : G) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
    rfl

/-- Coefficient of a residue class $r \in \mathbb{Z}/d\mathbb{Z}$ in $\phi_d(\alpha)$ as the fiber
sum over $a \in \mathrm{Supp}(\alpha)$ with $a \equiv r \pmod d$. -/
theorem coeff_mahlerModHom (d : ℕ) (α : MonoidAlgebra ℤ ℤ⁰) (r : ZMod d) :
    (mahlerModHom d α).coeff r =
      ∑ a ∈ α.coeff.support.filter (fun a : ℤ⁰ ↦ ((a : ℤ) : ZMod d) = r), α.coeff a := by
  classical
  conv_lhs => rw [monoidAlgebra_eq_sum_support α]
  rw [map_sum, coeff_finset_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [mahlerModHom_single]
  change (Finsupp.single ((a : ℤ) : ZMod d) (α.coeff a)) r = _
  by_cases h : ((a : ℤ) : ZMod d) = r <;> simp [h]

theorem mahlerModHom_surjective {d : ℕ} (hd : 0 < d) :
    Function.Surjective (mahlerModHom d) := by
  intro β
  obtain ⟨f, hf⟩ := Finsupp.mapDomain_surjective (nonZeroIntToZMod_surjective hd) β.coeff
  refine ⟨MonoidAlgebra.ofCoeff f, ?_⟩
  ext r
  change (Finsupp.mapDomain (nonZeroIntToZMod d) f) r = β.coeff r
  rw [hf]

/-- Restriction $\phi_d|_{\Psi} : \mathbb{Z}[\mathbb{N}^\circ] \to
\mathbb{Z}[(\mathbb{Z}/d\mathbb{Z})^\circ]$ of $\phi_d$ to the positive Mahler algebra. -/
noncomputable def posMahlerModHom (d : ℕ) : MonoidAlgebra ℤ ℕ+ →+* MonoidAlgebra ℤ (ZMod d) :=
  (mahlerModHom d).comp posToMahler

theorem posMahlerModHom_def (d : ℕ) :
    posMahlerModHom d = (mahlerModHom d).comp posToMahler := by rfl

@[simp, grind =]
theorem posMahlerModHom_apply (d : ℕ) (α : MonoidAlgebra ℤ ℕ+) :
    posMahlerModHom d α = mahlerModHom d (posToMahler α) := by rfl

/-- Augmentation ring homomorphism $\epsilon : \mathbb{Z}[\mathbb{N}^\circ] \to \mathbb{Z}$
sending $\sum_m n_m [m] \mapsto \sum_m n_m$. -/
noncomputable def posAugmentation : MonoidAlgebra ℤ ℕ+ →+* ℤ :=
  MonoidAlgebra.liftNCRingHom (RingHom.id ℤ) (1 : ℕ+ →* ℤ) fun _ _ ↦ Commute.all _ _

theorem posAugmentation_def :
    posAugmentation =
      MonoidAlgebra.liftNCRingHom (RingHom.id ℤ) (1 : ℕ+ →* ℤ) fun _ _ ↦ Commute.all _ _ := by
  rfl

@[simp, grind =]
theorem posAugmentation_single (m : ℕ+) (c : ℤ) :
    posAugmentation (MonoidAlgebra.single m c) = c := by
  rw [posAugmentation_def, MonoidAlgebra.liftNCRingHom_single]
  simp

theorem posAugmentation_eq_sum_support (α : MonoidAlgebra ℤ ℕ+) :
    posAugmentation α = ∑ m ∈ α.coeff.support, α.coeff m := by
  conv_lhs => rw [monoidAlgebra_eq_sum_support α]
  simp [map_sum]

/-! ### Möbius–Mahler Elements $\varphi_n$ and $\psi_n$ -/

private lemma divisor_pos {n d : ℕ} (hd : d ∈ n.divisors) : 0 < d := by
  rw [Nat.mem_divisors] at hd
  exact Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hd.2 hd.1)

private lemma div_divisor_pos {n d : ℕ} (hd : d ∈ n.divisors) : 0 < n / d := by
  have hd_pos : 0 < d := divisor_pos hd
  rw [Nat.mem_divisors] at hd
  exact Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hd.2) hd.1) hd_pos

/-- Named constructor for `ℕ+` preserving the `ℕ+` type annotation across `rw` steps. -/
def mkPNat (d : ℕ) (hd : 0 < d) : ℕ+ := ⟨d, hd⟩

@[simp, grind =]
theorem coe_mkPNat (d : ℕ) (hd : 0 < d) : (mkPNat d hd : ℕ) = d := by rfl

@[simp]
theorem pnatToNonZeroInt_mkPNat (d : ℕ) (hd : 0 < d) :
    pnatToNonZeroInt (mkPNat d hd) =
      ⟨(d : ℤ), mem_nonZeroDivisors_of_ne_zero (Int.natCast_ne_zero.mpr hd.ne')⟩ := by
  ext; rfl

/-- Classical Möbius–Mahler operator $\varphi_n = \sum_{d \mid n} \mu(d)\,[n/d] \in
\mathbb{Z}[\mathbb{N}^\circ]$ (vanishing at $n = 0$). -/
noncomputable def posPhi (n : ℕ) : MonoidAlgebra ℤ ℕ+ :=
  ∑ d ∈ n.divisors, if hd : 0 < n / d then MonoidAlgebra.single (mkPNat (n / d) hd) (μ d) else 0

theorem posPhi_def (n : ℕ) :
    posPhi n = ∑ d ∈ n.divisors,
      if hd : 0 < n / d then MonoidAlgebra.single (mkPNat (n / d) hd) (μ d) else 0 := by rfl

/-- Normalized Möbius–Mahler operator $\psi_n = \sum_{d \mid n} \mu(d)\,[d] \in
\mathbb{Z}[\mathbb{N}^\circ]$ (vanishing at $n = 0$). -/
noncomputable def posPsi (n : ℕ) : MonoidAlgebra ℤ ℕ+ :=
  ∑ d ∈ n.divisors, if hd : 0 < d then MonoidAlgebra.single (mkPNat d hd) (μ d) else 0

theorem posPsi_def (n : ℕ) :
    posPsi n = ∑ d ∈ n.divisors,
      if hd : 0 < d then MonoidAlgebra.single (mkPNat d hd) (μ d) else 0 := by rfl

/-- Image of $\varphi_n$ in the full Mahler algebra $\mathbb{Z}[\mathbb{Z}^\circ]$. -/
noncomputable def mahlerPhi (n : ℕ) : MonoidAlgebra ℤ ℤ⁰ := posToMahler (posPhi n)

theorem mahlerPhi_def (n : ℕ) : mahlerPhi n = posToMahler (posPhi n) := by rfl

/-- Image of $\psi_n$ in the full Mahler algebra $\mathbb{Z}[\mathbb{Z}^\circ]$. -/
noncomputable def mahlerPsi (n : ℕ) : MonoidAlgebra ℤ ℤ⁰ := posToMahler (posPsi n)

theorem mahlerPsi_def (n : ℕ) : mahlerPsi n = posToMahler (posPsi n) := by rfl

@[simp, grind =]
theorem posPsi_zero : posPsi 0 = 0 := by simp [posPsi]

@[simp, grind =]
theorem mahlerPsi_zero : mahlerPsi 0 = 0 := by simp [mahlerPsi]

@[simp, grind =]
theorem posPsi_one : posPsi 1 = 1 := by
  rw [posPsi_def, Nat.divisors_one, Finset.sum_singleton, dite_eq_left zero_lt_one]
  have h1 : mkPNat 1 zero_lt_one = 1 := PNat.eq rfl
  rw [h1, ArithmeticFunction.moebius_apply_one, MonoidAlgebra.one_def]

@[simp, grind =]
theorem mahlerPsi_one : mahlerPsi 1 = 1 := by simp [mahlerPsi]

/-- Coefficient of $[m]$ in $\psi_n \in \mathbb{Z}[\mathbb{N}^\circ]$. -/
@[simp, grind =]
theorem coeff_posPsi (n : ℕ) (m : ℕ+) :
    (posPsi n).coeff m = if (m : ℕ) ∈ n.divisors then μ (m : ℕ) else 0 := by
  classical
  rw [posPsi_def, coeff_finset_sum]
  by_cases hm : (m : ℕ) ∈ n.divisors
  · rw [ite_eq_left hm, Finset.sum_eq_single (m : ℕ)]
    · rw [dite_eq_left m.pos]
      change (Finsupp.single (mkPNat (m : ℕ) m.pos) (μ (m : ℕ))) m = μ (m : ℕ)
      have hEq : mkPNat (m : ℕ) m.pos = m := PNat.eq rfl
      rw [hEq, Finsupp.single_eq_same]
    · intro d hd hne
      rw [dite_eq_left (divisor_pos hd)]
      change (Finsupp.single (mkPNat d (divisor_pos hd)) (μ d)) m = 0
      exact Finsupp.single_eq_of_ne fun hEq ↦ hne (congrArg PNat.val hEq).symm
    · intro hnot; exact (hnot hm).elim
  · rw [ite_eq_right hm]
    refine Finset.sum_eq_zero fun d hd ↦ ?_
    rw [dite_eq_left (divisor_pos hd)]
    change (Finsupp.single (mkPNat d (divisor_pos hd)) (μ d)) m = 0
    exact Finsupp.single_eq_of_ne fun hEq ↦ hm ((congrArg PNat.val hEq) ▸ hd)

/-- Explicit divisor-sum expansion of $\psi_n \in \mathbb{Z}[\mathbb{Z}^\circ]$. -/
theorem mahlerPsi_eq_sum_divisors (n : ℕ) :
    mahlerPsi n = ∑ d ∈ n.divisors,
      if hd : 0 < d then
        MonoidAlgebra.single ⟨(d : ℤ), mem_nonZeroDivisors_of_ne_zero (by positivity)⟩ (μ d)
      else 0 := by
  rw [mahlerPsi_def, posPsi_def, map_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [dite_eq_left (divisor_pos hd), dite_eq_left (divisor_pos hd), posToMahler_single,
    pnatToNonZeroInt_mkPNat]

/-- Explicit divisor-sum expansion of $\varphi_n \in \mathbb{Z}[\mathbb{Z}^\circ]$. -/
theorem mahlerPhi_eq_sum_divisors (n : ℕ) :
    mahlerPhi n = ∑ d ∈ n.divisors,
      if hd : 0 < n / d then
        MonoidAlgebra.single ⟨((n / d : ℕ) : ℤ),
          mem_nonZeroDivisors_of_ne_zero (by positivity)⟩ (μ d)
      else 0 := by
  rw [mahlerPhi_def, posPhi_def, map_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [dite_eq_left (div_divisor_pos hd), dite_eq_left (div_divisor_pos hd), posToMahler_single,
    pnatToNonZeroInt_mkPNat]

/-- Coefficient of $[a]$ in $\psi_n \in \mathbb{Z}[\mathbb{Z}^\circ]$. -/
theorem coeff_mahlerPsi (n : ℕ) (a : ℤ⁰) :
    (mahlerPsi n).coeff a =
      if 0 < (a : ℤ) ∧ (a : ℤ).toNat ∈ n.divisors then μ (a : ℤ).toNat else 0 := by
  rcases lt_trichotomy (a : ℤ) 0 with hneg | hzero | hpos
  · rw [ite_eq_right (fun h ↦ not_lt_of_gt hneg h.1)]
    change (Finsupp.mapDomain pnatToNonZeroInt (posPsi n).coeff) a = 0
    rw [Finsupp.mapDomain_of_notMem_range]
    rintro ⟨m, hm⟩
    have : (0 : ℤ) < (a : ℤ) := by rw [← hm]; exact Int.natCast_pos.mpr m.pos
    exact lt_asymm hneg this
  · exact (mem_nonZeroDivisors_iff_ne_zero.mp a.2 hzero).elim
  · let m : ℕ+ := ⟨(a : ℤ).toNat, by omega⟩
    have hm : pnatToNonZeroInt m = a := Subtype.ext (Int.toNat_of_nonneg hpos.le)
    rw [← hm, mahlerPsi_def, coeff_posToMahler_pnat, coeff_posPsi]
    have hp' : 0 < (pnatToNonZeroInt m : ℤ) := by rw [coe_pnatToNonZeroInt]; exact_mod_cast m.pos
    have ht' : (pnatToNonZeroInt m : ℤ).toNat = (m : ℕ) := by simp [coe_pnatToNonZeroInt]
    by_cases hmd : (m : ℕ) ∈ n.divisors
    · rw [ite_eq_left hmd, ite_eq_left ⟨hp', ht' ▸ hmd⟩, ht']
    · rw [ite_eq_right hmd, ite_eq_right (fun h ↦ hmd (ht' ▸ h.2))]

/-- Characterization of the support of $\psi_n \in \mathbb{Z}[\mathbb{Z}^\circ]$. -/
theorem mem_support_mahlerPsi_iff {n : ℕ} {a : ℤ⁰} :
    a ∈ (mahlerPsi n).coeff.support ↔
      ∃ d ∈ n.divisors, Squarefree d ∧ (a : ℤ) = d := by
  rw [Finsupp.mem_support_iff, coeff_mahlerPsi]
  constructor
  · intro h
    split_ifs at h with hcond
    · refine ⟨(a : ℤ).toNat, hcond.2, ?_, (Int.toNat_of_nonneg hcond.1.le).symm⟩
      by_contra hnsq
      exact h (ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq)
    · exact (h rfl).elim
  · rintro ⟨d, hd, hsq, had⟩
    have hdpos : 0 < d := divisor_pos hd
    have hpos : 0 < (a : ℤ) := by rw [had]; exact_mod_cast hdpos
    have htoNat : (a : ℤ).toNat = d := by rw [had]; simp
    rw [ite_eq_left ⟨hpos, htoNat ▸ hd⟩, htoNat]
    exact ArithmeticFunction.moebius_ne_zero_iff_squarefree.mpr hsq

/-- For a prime $p$, $\psi_p = 1 - [p]$ in $\mathbb{Z}[\mathbb{N}^\circ]$. -/
theorem posPsi_prime {p : ℕ} (hp : p.Prime) :
    posPsi p = 1 - MonoidAlgebra.single (mkPNat p hp.pos) 1 := by
  rw [posPsi_def, hp.divisors, Finset.sum_pair hp.ne_one.symm, dite_eq_left zero_lt_one,
    dite_eq_left hp.pos, ArithmeticFunction.moebius_apply_one,
    ArithmeticFunction.moebius_apply_prime hp, MonoidAlgebra.one_def]
  have h1 : mkPNat 1 zero_lt_one = 1 := PNat.eq rfl
  have hneg : MonoidAlgebra.single (mkPNat p hp.pos) (-1 : ℤ) =
      -MonoidAlgebra.single (mkPNat p hp.pos) 1 := by simp
  rw [h1, hneg, ← sub_eq_add_neg]

/-- For a prime $p$, $\psi_p = 1 - [p]$ in $\mathbb{Z}[\mathbb{Z}^\circ]$. -/
theorem mahlerPsi_prime {p : ℕ} (hp : p.Prime) :
    mahlerPsi p = 1 - MonoidAlgebra.single
      ⟨(p : ℤ), mem_nonZeroDivisors_of_ne_zero (Int.natCast_ne_zero.mpr hp.ne_zero)⟩ 1 := by
  rw [mahlerPsi_def, posPsi_prime hp, map_sub, map_one, posToMahler_single, pnatToNonZeroInt_mkPNat]

/-- Coprime multiplicativity $\psi_{m n} = \psi_m \psi_n$ in $\mathbb{Z}[\mathbb{N}^\circ]$. -/
theorem posPsi_mul_of_coprime {m n : ℕ} (hcop : Nat.Coprime m n) :
    posPsi (m * n) = posPsi m * posPsi n := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  classical
  rw [posPsi_def, posPsi_def, posPsi_def, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun p : ℕ × ℕ ↦ fun _ ↦ p.1 * p.2) ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ hab
    rw [Finset.mem_product] at hab
    exact Nat.mem_divisors.mpr
      ⟨mul_dvd_mul (Nat.dvd_of_mem_divisors hab.1) (Nat.dvd_of_mem_divisors hab.2),
        mul_ne_zero hm0 hn0⟩
  · rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ hEq
    dsimp at hEq
    rw [Finset.mem_product] at h₁ h₂
    dsimp at h₁ h₂
    have hg1 : Nat.gcd (a₁ * b₁) m = a₁ := by
      rw [Nat.gcd_comm, (hcop.coprime_dvd_right
        (Nat.dvd_of_mem_divisors h₁.2)).symm.gcd_mul_right_cancel_right a₁]
      exact Nat.gcd_eq_right (Nat.dvd_of_mem_divisors h₁.1)
    have hg2 : Nat.gcd (a₂ * b₂) m = a₂ := by
      rw [Nat.gcd_comm, (hcop.coprime_dvd_right
        (Nat.dvd_of_mem_divisors h₂.2)).symm.gcd_mul_right_cancel_right a₂]
      exact Nat.gcd_eq_right (Nat.dvd_of_mem_divisors h₂.1)
    have haEq : a₁ = a₂ := by rw [← hg1, hEq, hg2]
    subst haEq
    have hbEq : b₁ = b₂ := Nat.eq_of_mul_eq_mul_left (divisor_pos h₁.1) hEq
    subst hbEq; rfl
  · intro d hd
    have hdm : Nat.gcd d m ∈ m.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d m, hm0⟩
    have hdn : Nat.gcd d n ∈ n.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d n, hn0⟩
    have hprod : Nat.gcd d m * Nat.gcd d n = d :=
      (hcop.gcd_mul d).symm.trans (Nat.gcd_eq_left (Nat.dvd_of_mem_divisors hd))
    exact ⟨(Nat.gcd d m, Nat.gcd d n), Finset.mem_product.mpr ⟨hdm, hdn⟩, hprod⟩
  · rintro ⟨a, b⟩ hab
    rw [Finset.mem_product] at hab
    have ha_pos : 0 < a := divisor_pos hab.1
    have hb_pos : 0 < b := divisor_pos hab.2
    rw [dite_eq_left ha_pos, dite_eq_left hb_pos, dite_eq_left (mul_pos ha_pos hb_pos),
      MonoidAlgebra.single_mul_single]
    have hcop_ab : Nat.Coprime a b :=
      (hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors hab.1)).coprime_dvd_right
        (Nat.dvd_of_mem_divisors hab.2)
    have hmu := (ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_ab).symm
    have hp : mkPNat a ha_pos * mkPNat b hb_pos = mkPNat (a * b) (mul_pos ha_pos hb_pos) :=
      PNat.eq rfl
    rw [hp, hmu]

/-- Coprime multiplicativity $\psi_{m n} = \psi_m \psi_n$ in $\mathbb{Z}[\mathbb{Z}^\circ]$. -/
theorem mahlerPsi_mul_of_coprime {m n : ℕ} (hcop : Nat.Coprime m n) :
    mahlerPsi (m * n) = mahlerPsi m * mahlerPsi n := by
  rw [mahlerPsi_def, posPsi_mul_of_coprime hcop, map_mul, ← mahlerPsi_def, ← mahlerPsi_def]

/-- On a squarefree integer $n$, $\psi_n = \mu(n)\varphi_n$ in $\mathbb{Z}[\mathbb{N}^\circ]$. -/
theorem posPsi_eq_moebius_smul_posPhi_of_squarefree {n : ℕ} (hsq : Squarefree n) :
    posPsi n = μ n • posPhi n := by
  have hn0 : n ≠ 0 := hsq.ne_zero
  rw [posPhi_def, Finset.smul_sum, posPsi_def]
  symm
  refine Finset.sum_bij (fun d _ ↦ n / d) ?_ ?_ ?_ ?_
  · intro d hd
    exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), hn0⟩
  · intro a ha b hb hEq
    rw [← Nat.div_div_self (Nat.dvd_of_mem_divisors ha) hn0, hEq,
      Nat.div_div_self (Nat.dvd_of_mem_divisors hb) hn0]
  · intro b hb
    refine ⟨n / b, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hb), hn0⟩,
      Nat.div_div_self (Nat.dvd_of_mem_divisors hb) hn0⟩
  · intro d hd
    have hnd_pos : 0 < n / d := div_divisor_pos hd
    rw [dite_eq_left hnd_pos, dite_eq_left hnd_pos]
    have hsmul : μ n • MonoidAlgebra.single (mkPNat (n / d) hnd_pos) (μ d) =
        MonoidAlgebra.single (mkPNat (n / d) hnd_pos) (μ n * μ d) := by
      ext k
      change μ n * (Finsupp.single _ (μ d)) k = (Finsupp.single _ (μ n * μ d)) k
      by_cases hk : mkPNat (n / d) hnd_pos = k <;> simp [hk]
    rw [hsmul]
    congr 1
    have hdvd : d ∣ n := Nat.dvd_of_mem_divisors hd
    have hcop : Nat.Coprime d (n / d) := by
      refine Nat.coprime_of_dvd' fun p hp hpd hpnd ↦ ?_
      obtain ⟨k, hk⟩ := hdvd
      have hnd : n / d = k := by rw [hk, Nat.mul_div_cancel_left _ (divisor_pos hd)]
      exact (hp.not_isUnit (hsq p (hk ▸ mul_dvd_mul hpd (hnd ▸ hpnd)))).elim
    have hmu : μ n = μ d * μ (n / d) := by
      conv_lhs => rw [← Nat.mul_div_cancel' hdvd]
      exact ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop
    have hsqd : Squarefree d := hsq.squarefree_of_dvd hdvd
    have hmud2 : μ d * μ d = 1 := by
      rcases ArithmeticFunction.moebius_ne_zero_iff_eq_or.mp
        (ArithmeticFunction.moebius_ne_zero_iff_squarefree.mpr hsqd) with h1 | h1 <;> simp [h1]
    calc μ n * μ d = (μ d * μ (n / d)) * μ d := by rw [hmu]
      _ = (μ d * μ d) * μ (n / d) := by ring
      _ = μ (n / d) := by rw [hmud2, one_mul]

/-- On a squarefree integer $n$, $\psi_n = \mu(n)\varphi_n$ in $\mathbb{Z}[\mathbb{Z}^\circ]$. -/
theorem mahlerPsi_eq_moebius_smul_mahlerPhi_of_squarefree {n : ℕ} (hsq : Squarefree n) :
    mahlerPsi n = μ n • mahlerPhi n := by
  rw [mahlerPsi_def, posPsi_eq_moebius_smul_posPhi_of_squarefree hsq, map_zsmul, ← mahlerPhi_def]

/-- On a squarefree integer $n$, $\psi_n = \prod_{p \mid n} (1 - [p])$ in
$\mathbb{Z}[\mathbb{Z}^\circ]$. -/
theorem mahlerPsi_eq_prod_primeFactors_of_squarefree {n : ℕ} (hsq : Squarefree n) :
    mahlerPsi n = ∏ p ∈ n.primeFactors,
      (if hp : 0 < p then
        1 - MonoidAlgebra.single
          ⟨(p : ℤ), mem_nonZeroDivisors_of_ne_zero (Int.natCast_ne_zero.mpr hp.ne')⟩ 1
      else 1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn1 : n = 1
    · subst hn1; simp
    · have hn0 : n ≠ 0 := hsq.ne_zero
      obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hn1
      obtain ⟨m, rfl⟩ := hpdvd
      have hm0 : m ≠ 0 := right_ne_zero_of_mul hn0
      have hsq_m : Squarefree m := hsq.squarefree_of_dvd (dvd_mul_left m p)
      have hnotdvd : ¬ p ∣ m := fun hpm ↦ hp.not_isUnit (hsq p (mul_dvd_mul_left p hpm))
      have hcop : Nat.Coprime p m := hp.coprime_iff_not_dvd.mpr hnotdvd
      have hlt : m < p * m := lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hm0) hp.one_lt
      have hpf : (p * m).primeFactors = insert p m.primeFactors := by
        rw [Nat.primeFactors_mul hp.ne_zero hm0, hp.primeFactors, Finset.singleton_union]
      have hpnot : p ∉ m.primeFactors := fun h ↦ hnotdvd (Nat.dvd_of_mem_primeFactors h)
      rw [mahlerPsi_mul_of_coprime hcop, mahlerPsi_prime hp, ih m hlt hsq_m, hpf,
        Finset.prod_insert hpnot, dite_eq_left hp.pos]

/-- For $n > 1$, the augmentation $\epsilon(\psi_n) = \sum_{d \mid n} \mu(d)$ vanishes. -/
theorem posAugmentation_posPsi_of_one_lt {n : ℕ} (hn : 1 < n) :
    posAugmentation (posPsi n) = 0 := by
  rw [posPsi_def, map_sum]
  have hsum : (∑ d ∈ n.divisors, posAugmentation
      (if hd : 0 < d then MonoidAlgebra.single (mkPNat d hd) (μ d) else 0)) =
      ∑ d ∈ n.divisors, μ d := by
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [dite_eq_left (divisor_pos hd), posAugmentation_single]
  rw [hsum]
  have happ := congrArg (fun f : ArithmeticFunction ℤ ↦ f n)
    ArithmeticFunction.moebius_mul_coe_zeta
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply_ne hn.ne'] at happ
  have hzeta : (∑ x ∈ n.divisorsAntidiagonal,
      μ x.1 * ((ArithmeticFunction.zeta : ArithmeticFunction ℤ) x.2)) =
      ∑ x ∈ n.divisorsAntidiagonal, μ x.1 := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hx2 : x.2 ≠ 0 :=
      right_ne_zero_of_mul (by rw [(Nat.mem_divisorsAntidiagonal.mp hx).1]; omega)
    simp [ArithmeticFunction.zeta_apply, hx2]
  rw [hzeta, Nat.sum_divisorsAntidiagonal (f := fun x _ ↦ μ x)] at happ
  exact happ


end Papers.arxiv_2606_02324
