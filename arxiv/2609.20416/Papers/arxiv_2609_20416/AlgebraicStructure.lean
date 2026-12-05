module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Małgorzata Nowak-Kępczyk, "Long-Lived
   Carpet-Like Transients in Time-Dependent Modular Discrete Laplacian Dynamics",
   arXiv:2609.20416, https://arxiv.org/abs/2609.20416v1, DOI:
   https://doi.org/10.1016/j.chaos.2026.119230. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.LatticePolygon
public import Papers.arxiv_2609_20416.Basic

import Mathlib.FieldTheory.Finite.Basic

/-!
# Algebraic Operator Structure, Frobenius Recurrence, Geometry, and Modular Collapse

This module formalizes the linear-operator formulation of discrete mask Laplacians on
$\mathbb{Z}^2$, the multinomial Frobenius identity and $p$-adic template/epoch replication under
constant prime moduli, dihedral symmetry inheritance and Minkowski convex-hull envelopes, and
divisor projection, Chinese Remainder Theorem decomposition, effective-seed replacement, and
even-modulus insertion collapse for time-dependent modular discrete Laplacian dynamics.

## Main declarations

- **Translation Operators and Endomorphism Laplacian**: `translateEnd`, `translateEnd_zero`,
  `translateEnd_add`, `commute_translateEnd`, `translateEnd_pow`, `laplacianEnd`,
  `laplacianEnd_int_natCast`, `laplacianEnd_zmod_natCast`, `commute_laplacianEnd_translateEnd`,
  `zmod_evolve_constSchedule`, `evolve_constSchedule_eq_zmod_val`.
- **Frobenius Identity and $p$-adic Replication**: `sum_smul_pow_prime_pow`,
  `sum_smul_pow_prime_pow_zmod`, `laplacianEnd_zmod_pow_prime_pow`,
  `zmod_evolve_constSchedule_prime_pow_add`, `impulseCoeff`, `finite_support_impulseCoeff`,
  `laplacianEnd_zmod_pow_eq_sum_impulseCoeff`, `laplacianEnd_zmod_pow_mul_prime_pow`,
  `evolve_constSchedule_prime_pow_replica`, `support_evolve_constSchedule_prime_pow_replica`,
  `support_evolve_constSchedule_prime_pow_replica_of_pos`,
  `support_evolve_constSchedule_prime_pow_epoch_replica`.
- **Mask-Induced Geometry and Symmetry Inheritance**: `MaskInvariantUnder`,
  `ConfigInvariantUnder`, `maskLaplacian_comp_symm`, `modularStep_comp_symm`,
  `evolve_invariant_of_mask_and_seed_invariant`, `mem_support_evolve_symm_iff`,
  `reflectXEquiv`, `reflectYEquiv`, `swapXYEquiv`, `rot90Equiv`,
  `support_evolve_subset_minkowski`, `convexHull_support_evolve_subset`.
- **Divisor Projection, Chinese Remainder Decomposition, and Insertion Collapse**:
  `evolve_mod_eq_evolve_constSchedule_mod`, `evolve_mod_eq_constSchedule_of_dvd`,
  `zmod_evolve_eq_constSchedule_of_dvd`, `chineseRemainder_evolve_constSchedule`,
  `support_evolve_constSchedule_mul_coprime`, `support_evolve_constSchedule_six`,
  `evolve_singleInsertSchedule_add_two`, `evolve_eq_constSchedule_two_of_even_schedule`,
  `evolve_singleInsertSchedule_eq_constSchedule_two_of_even`,
  `evolve_periodicInsertSchedule_eq_constSchedule_two_of_even`.

## Source correspondence

- Section 2.6: `translateEnd`, `laplacianEnd`, `sum_smul_pow_prime_pow`,
  `sum_smul_pow_prime_pow_zmod`, `laplacianEnd_zmod_pow_prime_pow`.
- Section 3.1: `MaskInvariantUnder`, `ConfigInvariantUnder`,
  `maskLaplacian_comp_symm`, `modularStep_comp_symm`,
  `evolve_invariant_of_mask_and_seed_invariant`, `mem_support_evolve_symm_iff`,
  `reflectXEquiv`, `reflectYEquiv`, `swapXYEquiv`, `rot90Equiv`,
  `support_evolve_subset_minkowski`, `convexHull_support_evolve_subset`.
- Section 3.2.1: `zmod_evolve_constSchedule`,
  `evolve_constSchedule_eq_zmod_val`, `zmod_evolve_constSchedule_prime_pow_add`, `impulseCoeff`,
  `finite_support_impulseCoeff`, `laplacianEnd_zmod_pow_mul_prime_pow`,
  `evolve_constSchedule_prime_pow_replica`, `support_evolve_constSchedule_prime_pow_replica`,
  `support_evolve_constSchedule_prime_pow_epoch_replica`.
- Section 3.2.3: `evolve_mod_eq_constSchedule_of_dvd`, `zmod_evolve_eq_constSchedule_of_dvd`,
  `chineseRemainder_evolve_constSchedule`, `support_evolve_constSchedule_mul_coprime`,
  `support_evolve_constSchedule_six`.
- Section 3.3: `evolve_singleInsertSchedule_add_two`,
  `evolve_singleInsertSchedule_eq_constSchedule_two_of_even`,
  `evolve_periodicInsertSchedule_eq_constSchedule_two_of_even`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Pointwise

namespace ModularLaplacian

/-! ### Translation Operators and Endomorphism Formulation of $L_M$ -/

section TranslationOperators

/-- The lattice translation endomorphism $\tau_v : (\mathbb{Z}^2 \to R) \to_R (\mathbb{Z}^2 \to R)$
acting by $(\tau_v f)(p) = f(p + v)$ for $v \in \mathbb{Z}^2$. -/
def translateEnd (R : Type*) [Semiring R] (v : ℤ × ℤ) : Module.End R (ℤ × ℤ → R) where
  toFun f p := f (p + v)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem translateEnd_def (R : Type*) [Semiring R] (v : ℤ × ℤ) (f : ℤ × ℤ → R) :
    translateEnd R v f = fun p ↦ f (p + v) :=
  rfl

@[simp, grind =]
theorem translateEnd_apply (R : Type*) [Semiring R] (v : ℤ × ℤ) (f : ℤ × ℤ → R) (p : ℤ × ℤ) :
    translateEnd R v f p = f (p + v) :=
  rfl

@[simp]
theorem translateEnd_zero (R : Type*) [Semiring R] : translateEnd R 0 = 1 := by
  ext f p
  simp

/-- Composition of lattice translation operators adds their shift vectors:
$\tau_{u + v} = \tau_u \circ \tau_v$. -/
theorem translateEnd_add (R : Type*) [Semiring R] (u v : ℤ × ℤ) :
    translateEnd R (u + v) = translateEnd R u * translateEnd R v := by
  ext f p
  simp [add_assoc]

/-- Any two lattice translation endomorphisms commute. -/
theorem commute_translateEnd (R : Type*) [Semiring R] (u v : ℤ × ℤ) :
    Commute (translateEnd R u) (translateEnd R v) := by
  rw [Commute, SemiconjBy, ← translateEnd_add, ← translateEnd_add, add_comm]

/-- Iterating the translation operator $\tau_v$ $n$ times shifts by $n \cdot v$. -/
theorem translateEnd_pow (R : Type*) [Semiring R] (v : ℤ × ℤ) (n : ℕ) :
    translateEnd R v ^ n = translateEnd R ((n : ℤ) • v) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih, ← translateEnd_add]
    congr 1
    simp [add_smul]

/-- The discrete mask Laplacian endomorphism $L_M = \sum_{v \in M} \tau_v - |M| \cdot I$ acting on
lattice functions $\mathbb{Z}^2 \to R$ over a ring $R$. -/
def laplacianEnd (R : Type*) [Ring R] (M : Finset (ℤ × ℤ)) : Module.End R (ℤ × ℤ → R) :=
  (∑ v ∈ M, translateEnd R v) - M.card • (1 : Module.End R (ℤ × ℤ → R))

theorem laplacianEnd_def (R : Type*) [Ring R] (M : Finset (ℤ × ℤ)) :
    laplacianEnd R M = (∑ v ∈ M, translateEnd R v) - M.card • (1 : Module.End R (ℤ × ℤ → R)) :=
  rfl

/-- Over a commutative ring $R$, the degree term in `laplacianEnd` agrees with scalar multiplication
by `(|M| : R)`. -/
theorem laplacianEnd_eq_sum_sub_natCast_smul (R : Type*) [CommRing R] (M : Finset (ℤ × ℤ)) :
    laplacianEnd R M =
      (∑ v ∈ M, translateEnd R v) - (M.card : R) • (1 : Module.End R (ℤ × ℤ → R)) := by
  rw [laplacianEnd_def, Nat.cast_smul_eq_nsmul]

@[simp, grind =]
theorem laplacianEnd_apply (R : Type*) [Ring R] (M : Finset (ℤ × ℤ)) (f : ℤ × ℤ → R)
    (p : ℤ × ℤ) :
    laplacianEnd R M f p = (∑ v ∈ M, f (p + v)) - (M.card : R) * f p := by
  rw [laplacianEnd_def, LinearMap.sub_apply, Pi.sub_apply, LinearMap.sum_apply, Finset.sum_apply]
  simp [nsmul_eq_mul]

/-- Evaluating `laplacianEnd ℤ M` on the integer cast of $u : \mathbb{Z}^2 \to \mathbb{N}$ recovers
the discrete integer mask Laplacian `maskLaplacian M u`. -/
theorem laplacianEnd_int_natCast (M : Finset (ℤ × ℤ)) (u : ℤ × ℤ → ℕ) (p : ℤ × ℤ) :
    laplacianEnd ℤ M (fun q ↦ (u q : ℤ)) p = maskLaplacian M u p := by
  rw [laplacianEnd_apply, maskLaplacian_eq_sum_mask_sub_degree]

/-- Evaluating `laplacianEnd (ZMod k) M` on the modular cast of $u : \mathbb{Z}^2 \to \mathbb{N}$
agrees with the $\mathrm{ZMod}\;k$ projection of `maskLaplacian M u`. -/
theorem laplacianEnd_zmod_natCast (k : ℕ) (M : Finset (ℤ × ℤ)) (u : ℤ × ℤ → ℕ) (p : ℤ × ℤ) :
    laplacianEnd (ZMod k) M (fun q ↦ (u q : ZMod k)) p = (maskLaplacian M u p : ZMod k) := by
  rw [laplacianEnd_apply, maskLaplacian_eq_sum_mask_sub_degree]
  push_cast
  rfl

/-- The discrete mask Laplacian endomorphism commutes with every lattice translation operator. -/
theorem commute_laplacianEnd_translateEnd (R : Type*) [Ring R] (M : Finset (ℤ × ℤ)) (v : ℤ × ℤ) :
    Commute (laplacianEnd R M) (translateEnd R v) := by
  rw [laplacianEnd_def]
  refine Commute.sub_left (Commute.sum_left M _ _ fun u _ ↦ commute_translateEnd R u v) ?_
  rw [nsmul_eq_mul, mul_one]
  exact Nat.cast_commute M.card (translateEnd R v)

private lemma fun_zmod_evolve_constSchedule (M : Finset (ℤ × ℤ)) (k : ℕ) [NeZero k]
    (u₀ : ℤ × ℤ → ℕ) (t : ℕ) :
    (fun p ↦ ((evolve M (constSchedule k) u₀ t p : ℕ) : ZMod k)) =
      (laplacianEnd (ZMod k) M ^ t) (fun q ↦ (u₀ q : ZMod k)) := by
  induction t with
  | zero =>
    ext p
    simp
  | succ n ih =>
    ext p
    rw [evolve_succ, constSchedule_apply, modularStep_apply, zmod_cast_modRep,
      ← laplacianEnd_zmod_natCast, ih, pow_succ', mul_apply_eq_comp]

/-- Under a constant positive modulus schedule $[k]^\infty$, the $\mathrm{ZMod}\;k$ projection of
the evolved configuration at step $t$ equals $L_M^t u_0$ over $\mathrm{ZMod}\;k$. -/
theorem zmod_evolve_constSchedule (M : Finset (ℤ × ℤ)) (k : ℕ) [NeZero k] (u₀ : ℤ × ℤ → ℕ)
    (t : ℕ) (p : ℤ × ℤ) :
    ((evolve M (constSchedule k) u₀ t p : ℕ) : ZMod k) =
      ((laplacianEnd (ZMod k) M ^ t) (fun q ↦ (u₀ q : ZMod k))) p :=
  congrFun (fun_zmod_evolve_constSchedule M k u₀ t) p

/-- For every positive step $t \ge 1$ under $[k]^\infty$ with $k \neq 0$, the integer representative
`evolve M (constSchedule k) u₀ t p` equals the canonical `.val` representative of
$(L_M^t u_0)(p)$ in $\mathrm{ZMod}\;k$. -/
theorem evolve_constSchedule_eq_zmod_val (M : Finset (ℤ × ℤ)) (k : ℕ) [NeZero k]
    (u₀ : ℤ × ℤ → ℕ) {t : ℕ} (ht : 1 ≤ t) (p : ℤ × ℤ) :
    evolve M (constSchedule k) u₀ t p =
      (((laplacianEnd (ZMod k) M ^ t) (fun q ↦ (u₀ q : ZMod k))) p).val := by
  have hlt : evolve M (constSchedule k) u₀ t p < k := by
    simpa only [constSchedule_apply] using
      evolve_lt (M := M) (k := constSchedule k) (u₀ := u₀) ht
        (by rw [constSchedule_apply]; exact NeZero.pos k) p
  rw [← zmod_evolve_constSchedule M k u₀ t p, ZMod.val_natCast_of_lt hlt]

end TranslationOperators

/-! ### Frobenius Operator Identity and $p$-adic Template / Epoch Replication -/

section Frobenius

private lemma charP_end_zmod (p : ℕ) [Fact p.Prime] {V : Type*} [AddCommGroup V]
    [Module (ZMod p) V] [Nontrivial V] :
    CharP (Module.End (ZMod p) V) p := by
  refine ⟨fun n ↦ ?_⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  constructor
  · intro hn
    have hnv : ((n : ZMod p) • v) = 0 := by
      have happ := LinearMap.congr_fun hn v
      simpa [natCast_apply_eq_smul, Nat.cast_smul_eq_nsmul (ZMod p) n v] using happ
    have hncast : (n : ZMod p) = 0 := by
      rcases smul_eq_zero.mp hnv with h0 | hv0
      · exact h0
      · exact False.elim (hv hv0)
    exact (ZMod.natCast_eq_zero_iff n p).mp hncast
  · intro hpn
    have hncast : (n : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff n p).mpr hpn
    ext x
    simp [← Nat.cast_smul_eq_nsmul (ZMod p) n x, hncast]

/-- Multinomial Frobenius identity for mutually commuting linear endomorphisms over
$\mathrm{ZMod}\;p$: $(\sum_{j \in J} a_j T_j)^{p^m} = \sum_{j \in J} a_j^{p^m} T_j^{p^m}$. -/
theorem sum_smul_pow_prime_pow {ι V : Type*} [AddCommGroup V] (p : ℕ) [Fact p.Prime]
    [Module (ZMod p) V] (J : Finset ι) (a : ι → ZMod p) (T : ι → Module.End (ZMod p) V)
    (hcomm : Set.Pairwise (J : Set ι) (fun i j ↦ Commute (T i) (T j))) (m : ℕ) :
    (∑ j ∈ J, a j • T j) ^ (p ^ m) = ∑ j ∈ J, (a j) ^ (p ^ m) • (T j) ^ (p ^ m) := by
  rcases subsingleton_or_nontrivial V with _ | _
  · exact Subsingleton.elim _ _
  · have : CharP (Module.End (ZMod p) V) p := charP_end_zmod p
    classical
    induction J using Finset.induction with
    | empty =>
      have hp0 : p ^ m ≠ 0 := pow_ne_zero m (Fact.out : p.Prime).ne_zero
      simp [zero_pow hp0]
    | insert i s hi ih =>
      have hcomm_s : Set.Pairwise (s : Set ι) (fun x y ↦ Commute (T x) (T y)) :=
        hcomm.mono (by intro x hx; exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem hx))
      have hcomm_head : Commute (a i • T i) (∑ j ∈ s, a j • T j) := by
        refine Commute.sum_right s _ _ fun j hj ↦ ?_
        have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
        have hTij : Commute (T i) (T j) :=
          hcomm (Finset.mem_coe.mpr (Finset.mem_insert_self i s))
            (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hj)) hij
        exact (hTij.smul_left (a i)).smul_right (a j)
      rw [Finset.sum_insert hi, Finset.sum_insert hi,
        add_pow_char_pow_of_commute (p := p) m hcomm_head, smul_pow, ih hcomm_s]

/-- Over $\mathrm{ZMod}\;p$ with $p$ prime, Fermat's identity $a^{p^m} = a$ simplifies the
multinomial Frobenius expansion to $(\sum_{j \in J} a_j T_j)^{p^m} = \sum_{j \in J} a_j T_j^{p^m}$
for mutually commuting endomorphisms $T_j$. -/
theorem sum_smul_pow_prime_pow_zmod {ι V : Type*} [AddCommGroup V] (p : ℕ) [Fact p.Prime]
    [Module (ZMod p) V] (J : Finset ι) (a : ι → ZMod p) (T : ι → Module.End (ZMod p) V)
    (hcomm : Set.Pairwise (J : Set ι) (fun i j ↦ Commute (T i) (T j))) (m : ℕ) :
    (∑ j ∈ J, a j • T j) ^ (p ^ m) = ∑ j ∈ J, a j • (T j) ^ (p ^ m) := by
  rw [sum_smul_pow_prime_pow p J a T hcomm m]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ZMod.pow_card_pow]

/-- **Frobenius Laplacian identity**: over $\mathrm{ZMod}\;p$ with $p$ prime,
$L_M^{p^m} = \sum_{v \in M} \tau_{p^m v} - |M| \cdot I$. -/
theorem laplacianEnd_zmod_pow_prime_pow (M : Finset (ℤ × ℤ)) (p : ℕ) [Fact p.Prime] (m : ℕ) :
    laplacianEnd (ZMod p) M ^ (p ^ m) =
      (∑ v ∈ M, translateEnd (ZMod p) ((p ^ m : ℤ) • v)) - (M.card : ZMod p) • 1 := by
  let a : Option {v // v ∈ M} → ZMod p
    | none => -(M.card : ZMod p)
    | some _ => 1
  let w : Option {v // v ∈ M} → ℤ × ℤ
    | none => 0
    | some v => v.1
  let T : Option {v // v ∈ M} → Module.End (ZMod p) (ℤ × ℤ → ZMod p) :=
    fun j ↦ translateEnd (ZMod p) (w j)
  have hcomm : Set.Pairwise (↑(Finset.univ : Finset (Option {v // v ∈ M})) :
      Set (Option {v // v ∈ M})) (fun i j ↦ Commute (T i) (T j)) :=
    fun i _ j _ _ ↦ commute_translateEnd (ZMod p) (w i) (w j)
  have hdecomp : laplacianEnd (ZMod p) M = ∑ j ∈ Finset.univ, a j • T j := by
    rw [laplacianEnd_eq_sum_sub_natCast_smul, Fintype.sum_option]
    simp only [a, T, w, translateEnd_zero, neg_smul, one_smul]
    rw [Finset.univ_eq_attach, Finset.sum_attach M (fun v ↦ translateEnd (ZMod p) v),
      sub_eq_neg_add]
  rw [hdecomp, sum_smul_pow_prime_pow_zmod p Finset.univ a T hcomm m, Fintype.sum_option]
  simp only [a, T, w, translateEnd_zero, one_pow, neg_smul, one_smul]
  have hsum :
      (∑ x : {v // v ∈ M}, translateEnd (ZMod p) x.1 ^ (p ^ m)) =
        ∑ v ∈ M, translateEnd (ZMod p) ((p ^ m : ℤ) • v) := by
    rw [Finset.univ_eq_attach,
      Finset.sum_attach M (fun v ↦ translateEnd (ZMod p) v ^ (p ^ m))]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [translateEnd_pow, Nat.cast_pow]
  rw [hsum, sub_eq_neg_add]

/-- Single-scale $p$-adic recurrence under constant prime modulus $[p]^\infty$:
$u_{p^m + r}(x) \equiv \sum_{v \in M} u_r(x + p^m v) - |M| u_r(x) \pmod p$. -/
theorem zmod_evolve_constSchedule_prime_pow_add (M : Finset (ℤ × ℤ)) (p : ℕ) [Fact p.Prime]
    (u₀ : ℤ × ℤ → ℕ) (m r : ℕ) (x : ℤ × ℤ) :
    ((evolve M (constSchedule p) u₀ (p ^ m + r) x : ℕ) : ZMod p) =
      (∑ v ∈ M, (evolve M (constSchedule p) u₀ r (x + (p ^ m : ℤ) • v) : ZMod p)) -
        (M.card : ZMod p) * (evolve M (constSchedule p) u₀ r x : ZMod p) := by
  rw [zmod_evolve_constSchedule, pow_add, mul_apply_eq_comp,
    ← fun_zmod_evolve_constSchedule M p u₀ r, laplacianEnd_zmod_pow_prime_pow]
  simp [LinearMap.sub_apply, LinearMap.sum_apply, Finset.sum_apply]

/-- Impulse-response coefficient $a_\nu \in \mathrm{ZMod}\;p$ of the $q$-step Laplacian operator
$L_M^q = \sum_\nu a_\nu \tau_\nu$, defined by evaluating $L_M^q(\delta_{(0, 0)})$ at $-\nu$. -/
def impulseCoeff (p : ℕ) (M : Finset (ℤ × ℤ)) (q : ℕ) (ν : ℤ × ℤ) : ZMod p :=
  ((laplacianEnd (ZMod p) M ^ q) (Pi.single (0, 0) 1)) (-ν)

theorem impulseCoeff_def (p : ℕ) (M : Finset (ℤ × ℤ)) (q : ℕ) (ν : ℤ × ℤ) :
    impulseCoeff p M q ν = ((laplacianEnd (ZMod p) M ^ q) (Pi.single (0, 0) 1)) (-ν) :=
  rfl

@[simp, grind =]
theorem impulseCoeff_zero (p : ℕ) (M : Finset (ℤ × ℤ)) (ν : ℤ × ℤ) :
    impulseCoeff p M 0 ν = if ν = (0, 0) then 1 else 0 := by
  rw [impulseCoeff_def, pow_zero, one_apply_eq_self, Pi.single_apply]
  congr 1
  exact propext ⟨fun h ↦ neg_eq_zero.mp h, fun h ↦ by simp [h]⟩

private lemma exists_laplacianEnd_pow_sum (R : Type*) [CommRing R] (M : Finset (ℤ × ℤ)) (q : ℕ) :
    ∃ c : ℤ × ℤ → R,
      laplacianEnd R M ^ q = ∑ ν ∈ q • insert (0, 0) M, c ν • translateEnd R ν := by
  set S₁ : Finset (ℤ × ℤ) := insert (0, 0) M
  induction q with
  | zero =>
    refine ⟨fun _ ↦ 1, ?_⟩
    have h0 : (0 : ℕ) • S₁ = ({(0, 0)} : Finset (ℤ × ℤ)) := zero_nsmul _
    rw [pow_zero, h0, Finset.sum_singleton, one_smul]
    exact (translateEnd_zero R).symm
  | succ n ih =>
    rcases ih with ⟨c, hc⟩
    let d : ℤ × ℤ → R := fun w ↦
      (if w ∈ M then (1 : R) else 0) - (if w = (0, 0) then (M.card : R) else 0)
    have hL : laplacianEnd R M = ∑ w ∈ S₁, d w • translateEnd R w := by
      rw [laplacianEnd_eq_sum_sub_natCast_smul]
      simp only [d, sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul]
      congr 1
      · rw [← Finset.sum_filter]
        have hfilt : S₁.filter (· ∈ M) = M := by
          ext w
          simp only [S₁, Finset.mem_filter, Finset.mem_insert, and_iff_right_iff_imp]
          exact fun hw ↦ Or.inr hw
        rw [hfilt]
      · rw [Finset.sum_ite_eq' S₁ (0, 0) (fun w ↦ (M.card : R) • translateEnd R w)]
        have h00 : ((0 : ℤ), (0 : ℤ)) = (0 : ℤ × ℤ) := rfl
        simp [S₁, h00]
    refine ⟨fun ν ↦ ∑ x ∈ ((n • S₁) ×ˢ S₁).filter (fun x ↦ x.1 + x.2 = ν), c x.1 * d x.2, ?_⟩
    rw [pow_succ, hc, hL, Finset.sum_mul_sum, ← Finset.sum_product']
    have hterm :
        (∑ x ∈ (n • S₁) ×ˢ S₁, (c x.1 • translateEnd R x.1) * (d x.2 • translateEnd R x.2)) =
          ∑ x ∈ (n • S₁) ×ˢ S₁, (c x.1 * d x.2) • translateEnd R (x.1 + x.2) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, ← translateEnd_add]
    rw [hterm]
    have hmaps : ∀ x ∈ (n • S₁) ×ˢ S₁, x.1 + x.2 ∈ (n + 1) • S₁ := by
      intro x hx
      rw [Finset.mem_product] at hx
      rw [succ_nsmul]
      exact Finset.add_mem_add hx.1 hx.2
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [(Finset.mem_filter.mp hx).2]

private lemma eval_sum_translateEnd_single_neg (p : ℕ) (S : Finset (ℤ × ℤ))
    (c : ℤ × ℤ → ZMod p) (ν₀ : ℤ × ℤ) :
    ((∑ ν ∈ S, c ν • translateEnd (ZMod p) ν) (Pi.single (0, 0) 1)) (-ν₀) =
      if ν₀ ∈ S then c ν₀ else 0 := by
  have h00 : ((0 : ℤ), (0 : ℤ)) = (0 : ℤ × ℤ) := rfl
  rw [h00]
  simp only [LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply, Pi.smul_apply,
    translateEnd_apply, smul_eq_mul]
  split_ifs with hν
  · rw [Finset.sum_eq_single ν₀]
    · simp
    · intro ν _ hne
      have hne0 : -ν₀ + ν ≠ 0 := fun h0 ↦ hne (neg_add_eq_zero.mp h0).symm
      rw [Pi.single_eq_of_ne hne0, mul_zero]
    · intro hnot
      exact False.elim (hnot hν)
  · refine Finset.sum_eq_zero fun ν hmem ↦ ?_
    have hne : ν ≠ ν₀ := fun h ↦ hν (h ▸ hmem)
    have hne0 : -ν₀ + ν ≠ 0 := fun h0 ↦ hne (neg_add_eq_zero.mp h0).symm
    rw [Pi.single_eq_of_ne hne0, mul_zero]

/-- Outside the $q$-fold Minkowski sum $q \cdot (M \cup \{(0, 0)\})$, the $q$-step impulse
coefficient vanishes. -/
theorem impulseCoeff_eq_zero_of_notMem (p : ℕ) (M : Finset (ℤ × ℤ)) (q : ℕ) {ν : ℤ × ℤ}
    (hν : ν ∉ q • insert (0, 0) M) :
    impulseCoeff p M q ν = 0 := by
  obtain ⟨c, hc⟩ := exists_laplacianEnd_pow_sum (ZMod p) M q
  rw [impulseCoeff_def, hc, eval_sum_translateEnd_single_neg, ite_eq_right hν]

/-- The support of `impulseCoeff p M q` is contained in the finite Minkowski sum
$q \cdot (M \cup \{(0, 0)\})$. -/
theorem support_impulseCoeff_subset (p : ℕ) (M : Finset (ℤ × ℤ)) (q : ℕ) :
    Function.support (impulseCoeff p M q) ⊆ ↑(q • insert (0, 0) M) := by
  intro ν hν
  by_contra hnot
  exact hν (impulseCoeff_eq_zero_of_notMem p M q (Finset.mem_coe.not.mp hnot))

/-- For every modulus $p$, finite mask $M$, and step count $q$, the $q$-step impulse response
`impulseCoeff p M q` has finite support. -/
theorem finite_support_impulseCoeff (p : ℕ) (M : Finset (ℤ × ℤ)) (q : ℕ) :
    (Function.support (impulseCoeff p M q)).Finite :=
  (q • insert (0, 0) M).finite_toSet.subset (support_impulseCoeff_subset p M q)

/-- Exact expansion of the $q$-step Laplacian operator $L_M^q$ over $\mathrm{ZMod}\;p$ as a finite
linear combination of lattice translations with coefficients `impulseCoeff p M q ν`. -/
theorem laplacianEnd_zmod_pow_eq_sum_impulseCoeff (p : ℕ) (M : Finset (ℤ × ℤ)) (q : ℕ) :
    laplacianEnd (ZMod p) M ^ q =
      ∑ ν ∈ q • insert (0, 0) M, impulseCoeff p M q ν • translateEnd (ZMod p) ν := by
  obtain ⟨c, hc⟩ := exists_laplacianEnd_pow_sum (ZMod p) M q
  rw [hc]
  refine Finset.sum_congr rfl fun ν hν ↦ ?_
  have heq : impulseCoeff p M q ν = c ν := by
    rw [impulseCoeff_def, hc, eval_sum_translateEnd_single_neg, ite_eq_left hν]
  rw [heq]

/-- Multi-step $p$-adic operator rescaling over $\mathrm{ZMod}\;p$ with $p$ prime:
$(L_M^{q p^m} f)(x) = \sum_\nu a_\nu f(x + p^m \nu)$ with coefficients
$a_\nu = \mathrm{impulseCoeff}\;p\;M\;q\;\nu$. -/
theorem laplacianEnd_zmod_pow_mul_prime_pow (M : Finset (ℤ × ℤ)) (p : ℕ) [Fact p.Prime]
    (q m : ℕ) (f : ℤ × ℤ → ZMod p) (x : ℤ × ℤ) :
    ((laplacianEnd (ZMod p) M ^ (q * p ^ m)) f) x =
      ∑ ν ∈ q • insert (0, 0) M, impulseCoeff p M q ν * f (x + (p ^ m : ℤ) • ν) := by
  have hcomm : Set.Pairwise (↑(q • insert (0, 0) M) : Set (ℤ × ℤ))
      (fun u v ↦ Commute (translateEnd (ZMod p) u) (translateEnd (ZMod p) v)) :=
    fun u _ v _ _ ↦ commute_translateEnd (ZMod p) u v
  rw [pow_mul, laplacianEnd_zmod_pow_eq_sum_impulseCoeff p M q,
    sum_smul_pow_prime_pow_zmod p _ _ _ hcomm m]
  simp only [LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply, Pi.smul_apply,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [translateEnd_pow, Nat.cast_pow, translateEnd_apply]

/-- **Separated $p$-adic template replication**: if the support of $u_r$ under constant prime
modulus $[p]^\infty$ lies inside a set $B \subseteq \mathbb{Z}^2$ of $\ell^\infty$-diameter strictly
less than $p^m$, then at every shifted coordinate $y - p^m \nu$ with $y \in B$,
$u_{q p^m + r}(y - p^m \nu) \equiv a_\nu u_r(y) \pmod p$. -/
theorem evolve_constSchedule_prime_pow_replica (M : Finset (ℤ × ℤ)) (p : ℕ) [Fact p.Prime]
    (u₀ : ℤ × ℤ → ℕ) (q m r : ℕ) {B : Set (ℤ × ℤ)}
    (hsupp : Function.support (evolve M (constSchedule p) u₀ r) ⊆ B)
    (hdiam : ∀ y ∈ B, ∀ z ∈ B, |y.1 - z.1| < (p ^ m : ℤ) ∧ |y.2 - z.2| < (p ^ m : ℤ))
    (ν : ℤ × ℤ) {y : ℤ × ℤ} (hy : y ∈ B) :
    ((evolve M (constSchedule p) u₀ (q * p ^ m + r) (y - (p ^ m : ℤ) • ν) : ℕ) : ZMod p) =
      impulseCoeff p M q ν * (evolve M (constSchedule p) u₀ r y : ZMod p) := by
  have hp_pos : (0 : ℤ) < (p : ℤ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m
  rw [zmod_evolve_constSchedule, pow_add, mul_apply_eq_comp,
    ← fun_zmod_evolve_constSchedule M p u₀ r, laplacianEnd_zmod_pow_mul_prime_pow]
  have hvanish : ∀ μ : ℤ × ℤ, μ ≠ ν →
      (evolve M (constSchedule p) u₀ r ((y - (p ^ m : ℤ) • ν) + (p ^ m : ℤ) • μ) : ZMod p) = 0 := by
    intro μ hμν
    set z : ℤ × ℤ := (y - (p ^ m : ℤ) • ν) + (p ^ m : ℤ) • μ
    by_cases hz_zero : evolve M (constSchedule p) u₀ r z = 0
    · simp [hz_zero]
    · have hzB : z ∈ B := hsupp hz_zero
      obtain ⟨hd1, hd2⟩ := hdiam y hy z hzB
      have heq1 : y.1 - z.1 = -((p : ℤ) ^ m * (μ.1 - ν.1)) := by
        simp only [z, Prod.fst_add, Prod.fst_sub, Prod.smul_fst, smul_eq_mul]
        ring
      have heq2 : y.2 - z.2 = -((p : ℤ) ^ m * (μ.2 - ν.2)) := by
        simp only [z, Prod.snd_add, Prod.snd_sub, Prod.smul_snd, smul_eq_mul]
        ring
      rw [heq1, abs_neg, abs_mul, abs_of_pos hp_pos] at hd1
      rw [heq2, abs_neg, abs_mul, abs_of_pos hp_pos] at hd2
      have h1 : |μ.1 - ν.1| = 0 := by nlinarith [abs_nonneg (μ.1 - ν.1)]
      have h2 : |μ.2 - ν.2| = 0 := by nlinarith [abs_nonneg (μ.2 - ν.2)]
      have hμ_eq : μ = ν := Prod.ext (sub_eq_zero.mp (abs_eq_zero.mp h1))
        (sub_eq_zero.mp (abs_eq_zero.mp h2))
      exact False.elim (hμν hμ_eq)
  by_cases hνS : ν ∈ q • insert (0, 0) M
  · rw [Finset.sum_eq_single ν]
    · rw [sub_add_cancel]
    · intro μ _ hμν
      rw [hvanish μ hμν, mul_zero]
    · intro hnot
      exact False.elim (hnot hνS)
  · rw [impulseCoeff_eq_zero_of_notMem p M q hνS, zero_mul]
    refine Finset.sum_eq_zero fun μ hμS ↦ ?_
    have hμν : μ ≠ ν := fun h ↦ hνS (h ▸ hμS)
    rw [hvanish μ hμν, mul_zero]

private lemma zmod_natCast_ne_zero_iff_of_lt {n p : ℕ} (h : n < p) :
    ((n : ℕ) : ZMod p) ≠ 0 ↔ n ≠ 0 :=
  not_congr <| by
    rw [ZMod.natCast_eq_zero_iff]
    exact ⟨fun hdvd ↦ Nat.eq_zero_of_dvd_of_lt hdvd h, fun hn ↦ hn ▸ dvd_zero p⟩

/-- **Support preservation under separated $p$-adic replication**: whenever $u_r < p$ pointwise,
$\mathrm{supp}(u_r) \subseteq B$ has $\ell^\infty$-diameter strictly below $p^m$, and
$a_\nu \neq 0$, the translated block around $-p^m \nu$ in $\mathrm{supp}(u_{q p^m + r})$ is an
exact copy of $\mathrm{supp}(u_r)$. -/
theorem support_evolve_constSchedule_prime_pow_replica (M : Finset (ℤ × ℤ)) (p : ℕ) [Fact p.Prime]
    (u₀ : ℤ × ℤ → ℕ) (q m r : ℕ)
    (hur : ∀ z, evolve M (constSchedule p) u₀ r z < p)
    {B : Set (ℤ × ℤ)}
    (hsupp : Function.support (evolve M (constSchedule p) u₀ r) ⊆ B)
    (hdiam : ∀ y ∈ B, ∀ z ∈ B, |y.1 - z.1| < (p ^ m : ℤ) ∧ |y.2 - z.2| < (p ^ m : ℤ))
    {ν : ℤ × ℤ} (hν : impulseCoeff p M q ν ≠ 0) {y : ℤ × ℤ} (hy : y ∈ B) :
    y - (p ^ m : ℤ) • ν ∈ Function.support (evolve M (constSchedule p) u₀ (q * p ^ m + r)) ↔
      y ∈ Function.support (evolve M (constSchedule p) u₀ r) := by
  by_cases hqr : q * p ^ m + r = 0
  · have hpm_pos : 0 < p ^ m := pow_pos (Fact.out : p.Prime).pos m
    have hq0 : q = 0 := by nlinarith
    have hr0 : r = 0 := by omega
    subst hq0; subst hr0
    rw [impulseCoeff_zero] at hν
    have hν0 : ν = 0 := by
      by_contra hne
      have hne' : ν ≠ (0, 0) := hne
      exact hν (by simp [hne'])
    simp [hν0]
  · have hpos : 1 ≤ q * p ^ m + r := Nat.one_le_iff_ne_zero.mpr hqr
    have hlt_lhs : evolve M (constSchedule p) u₀ (q * p ^ m + r) (y - (p ^ m : ℤ) • ν) < p := by
      simpa only [constSchedule_apply] using
        evolve_lt (M := M) (k := constSchedule p) (u₀ := u₀) hpos
          (by rw [constSchedule_apply]; exact (Fact.out : p.Prime).pos) (y - (p ^ m : ℤ) • ν)
    rw [Function.mem_support, Function.mem_support,
      ← zmod_natCast_ne_zero_iff_of_lt hlt_lhs, ← zmod_natCast_ne_zero_iff_of_lt (hur y),
      evolve_constSchedule_prime_pow_replica M p u₀ q m r hsupp hdiam ν hy]
    exact mul_ne_zero_iff.trans (and_iff_right hν)

/-- Specialization of `support_evolve_constSchedule_prime_pow_replica` to positive reference times
$r \ge 1$, where $u_r < p$ holds automatically. -/
theorem support_evolve_constSchedule_prime_pow_replica_of_pos (M : Finset (ℤ × ℤ)) (p : ℕ)
    [Fact p.Prime] (u₀ : ℤ × ℤ → ℕ) (q m : ℕ) {r : ℕ} (hr : 1 ≤ r) {B : Set (ℤ × ℤ)}
    (hsupp : Function.support (evolve M (constSchedule p) u₀ r) ⊆ B)
    (hdiam : ∀ y ∈ B, ∀ z ∈ B, |y.1 - z.1| < (p ^ m : ℤ) ∧ |y.2 - z.2| < (p ^ m : ℤ))
    {ν : ℤ × ℤ} (hν : impulseCoeff p M q ν ≠ 0) {y : ℤ × ℤ} (hy : y ∈ B) :
    y - (p ^ m : ℤ) • ν ∈ Function.support (evolve M (constSchedule p) u₀ (q * p ^ m + r)) ↔
      y ∈ Function.support (evolve M (constSchedule p) u₀ r) := by
  refine support_evolve_constSchedule_prime_pow_replica M p u₀ q m r (fun z ↦ ?_)
    hsupp hdiam hν hy
  simpa only [constSchedule_apply] using
    evolve_lt (M := M) (k := constSchedule p) (u₀ := u₀) hr
      (by rw [constSchedule_apply]; exact (Fact.out : p.Prime).pos) z

/-- **Global $p$-adic epoch repetition**: if an entire finite epoch $r \in [r_0, r_1]$ has
configurations bounded below $p$ with supports contained in a common box $B$ of
$\ell^\infty$-diameter strictly less than $p^m$, then every nonzero impulse offset $\nu$ replicates
the entire ordered sequence of supports across $r \in [r_0, r_1]$ at shift $-p^m \nu$. -/
theorem support_evolve_constSchedule_prime_pow_epoch_replica (M : Finset (ℤ × ℤ)) (p : ℕ)
    [Fact p.Prime] (u₀ : ℤ × ℤ → ℕ) (q m r₀ r₁ : ℕ) {B : Set (ℤ × ℤ)}
    (hur : ∀ r ∈ Finset.Icc r₀ r₁, ∀ z, evolve M (constSchedule p) u₀ r z < p)
    (hsupp : ∀ r ∈ Finset.Icc r₀ r₁, Function.support (evolve M (constSchedule p) u₀ r) ⊆ B)
    (hdiam : ∀ y ∈ B, ∀ z ∈ B, |y.1 - z.1| < (p ^ m : ℤ) ∧ |y.2 - z.2| < (p ^ m : ℤ))
    {ν : ℤ × ℤ} (hν : impulseCoeff p M q ν ≠ 0) {r : ℕ} (hr : r ∈ Finset.Icc r₀ r₁)
    {y : ℤ × ℤ} (hy : y ∈ B) :
    y - (p ^ m : ℤ) • ν ∈ Function.support (evolve M (constSchedule p) u₀ (q * p ^ m + r)) ↔
      y ∈ Function.support (evolve M (constSchedule p) u₀ r) :=
  support_evolve_constSchedule_prime_pow_replica M p u₀ q m r (hur r hr) (hsupp r hr) hdiam hν hy

end Frobenius

/-! ### Mask-Induced Geometry and Dihedral Symmetry Inheritance -/

section SymmetryAndGeometry

/-- A finite neighborhood mask $M \subseteq \mathbb{Z}^2$ is invariant under an additive lattice
automorphism $\gamma \in \mathrm{Aut}(\mathbb{Z}^2)$ when $\gamma(v) \in M \iff v \in M$ for all
$v \in \mathbb{Z}^2$. -/
def MaskInvariantUnder (M : Finset (ℤ × ℤ)) (γ : (ℤ × ℤ) ≃+ (ℤ × ℤ)) : Prop :=
  ∀ v : ℤ × ℤ, γ v ∈ M ↔ v ∈ M

theorem maskInvariantUnder_def (M : Finset (ℤ × ℤ)) (γ : (ℤ × ℤ) ≃+ (ℤ × ℤ)) :
    MaskInvariantUnder M γ ↔ ∀ v : ℤ × ℤ, γ v ∈ M ↔ v ∈ M :=
  Iff.rfl

@[simp, grind =]
theorem maskInvariantUnder_iff {M : Finset (ℤ × ℤ)} {γ : (ℤ × ℤ) ≃+ (ℤ × ℤ)} :
    MaskInvariantUnder M γ ↔ ∀ v : ℤ × ℤ, γ v ∈ M ↔ v ∈ M :=
  Iff.rfl

/-- Mask invariance is closed under composition of lattice automorphisms. -/
theorem MaskInvariantUnder.trans {M : Finset (ℤ × ℤ)} {γ₁ γ₂ : (ℤ × ℤ) ≃+ (ℤ × ℤ)}
    (h₁ : MaskInvariantUnder M γ₁) (h₂ : MaskInvariantUnder M γ₂) :
    MaskInvariantUnder M (γ₁.trans γ₂) := fun v ↦
  (h₂ (γ₁ v)).trans (h₁ v)

/-- A lattice configuration $u : \mathbb{Z}^2 \to \mathbb{N}$ is invariant under an additive
lattice automorphism $\gamma \in \mathrm{Aut}(\mathbb{Z}^2)$ when $u(\gamma(p)) = u(p)$ for all
$p \in \mathbb{Z}^2$. -/
def ConfigInvariantUnder (u : ℤ × ℤ → ℕ) (γ : (ℤ × ℤ) ≃+ (ℤ × ℤ)) : Prop :=
  ∀ p : ℤ × ℤ, u (γ p) = u p

theorem configInvariantUnder_def (u : ℤ × ℤ → ℕ) (γ : (ℤ × ℤ) ≃+ (ℤ × ℤ)) :
    ConfigInvariantUnder u γ ↔ ∀ p : ℤ × ℤ, u (γ p) = u p :=
  Iff.rfl

@[simp, grind =]
theorem configInvariantUnder_iff {u : ℤ × ℤ → ℕ} {γ : (ℤ × ℤ) ≃+ (ℤ × ℤ)} :
    ConfigInvariantUnder u γ ↔ ∀ p : ℤ × ℤ, u (γ p) = u p :=
  Iff.rfl

/-- Configuration invariance is closed under composition of lattice automorphisms. -/
theorem ConfigInvariantUnder.trans {u : ℤ × ℤ → ℕ} {γ₁ γ₂ : (ℤ × ℤ) ≃+ (ℤ × ℤ)}
    (h₁ : ConfigInvariantUnder u γ₁) (h₂ : ConfigInvariantUnder u γ₂) :
    ConfigInvariantUnder u (γ₁.trans γ₂) := fun p ↦
  (h₂ (γ₁ p)).trans (h₁ p)

/-- Equivariance of the integer mask Laplacian under any lattice automorphism $\gamma$ leaving the
mask $M$ invariant: $(L_M (u \circ \gamma))(p) = (L_M u)(\gamma(p))$. -/
theorem maskLaplacian_comp_symm {M : Finset (ℤ × ℤ)} {γ : (ℤ × ℤ) ≃+ (ℤ × ℤ)}
    (hM : MaskInvariantUnder M γ) (u : ℤ × ℤ → ℕ) (p : ℤ × ℤ) :
    maskLaplacian M (u ∘ γ) p = maskLaplacian M u (γ p) := by
  rw [maskLaplacian_eq_sum_mask_sub_degree, maskLaplacian_eq_sum_mask_sub_degree]
  congr 1
  refine Finset.sum_equiv γ.toEquiv (fun v ↦ (hM v).symm) fun v _ ↦ ?_
  simp [Function.comp_apply, map_add]

/-- Equivariance of a single modular Laplacian step under any lattice automorphism $\gamma$ leaving
the mask $M$ invariant. -/
theorem modularStep_comp_symm {M : Finset (ℤ × ℤ)} {γ : (ℤ × ℤ) ≃+ (ℤ × ℤ)}
    (hM : MaskInvariantUnder M γ) (k : ℕ) (u : ℤ × ℤ → ℕ) (p : ℤ × ℤ) :
    modularStep M k (u ∘ γ) p = modularStep M k u (γ p) := by
  rw [modularStep_apply, modularStep_apply, maskLaplacian_comp_symm hM]

/-- **$G_S \cap G_M$ symmetry inheritance**: every lattice automorphism $\gamma$ belonging to both
the mask symmetry group $G_M$ and the initial seed symmetry group $G_S$ is preserved at all
iteration steps $t \ge 0$ under any modulus schedule $k$. -/
theorem evolve_invariant_of_mask_and_seed_invariant {M : Finset (ℤ × ℤ)}
    {γ : (ℤ × ℤ) ≃+ (ℤ × ℤ)} (hM : MaskInvariantUnder M γ) (k : ℕ → ℕ)
    {u₀ : ℤ × ℤ → ℕ} (hu₀ : ConfigInvariantUnder u₀ γ) (t : ℕ) :
    ConfigInvariantUnder (evolve M k u₀ t) γ := by
  induction t with
  | zero => exact hu₀
  | succ n ih =>
    intro p
    have hcomp : evolve M k u₀ n ∘ γ = evolve M k u₀ n := funext ih
    rw [evolve_succ, ← modularStep_comp_symm hM, hcomp]

/-- Under any shared symmetry $\gamma \in G_S \cap G_M$, the support figure
$\mathrm{supp}(u_t)$ is invariant under $\gamma$ at every step $t \ge 0$. -/
theorem mem_support_evolve_symm_iff {M : Finset (ℤ × ℤ)} {γ : (ℤ × ℤ) ≃+ (ℤ × ℤ)}
    (hM : MaskInvariantUnder M γ) (k : ℕ → ℕ) {u₀ : ℤ × ℤ → ℕ}
    (hu₀ : ConfigInvariantUnder u₀ γ) (t : ℕ) (p : ℤ × ℤ) :
    γ p ∈ Function.support (evolve M k u₀ t) ↔ p ∈ Function.support (evolve M k u₀ t) := by
  rw [Function.mem_support, Function.mem_support,
    evolve_invariant_of_mask_and_seed_invariant hM k hu₀ t p]

/-- Horizontal coordinate reflection $(x, y) \mapsto (-x, y)$ as an additive automorphism of
$\mathbb{Z}^2$. -/
def reflectXEquiv : (ℤ × ℤ) ≃+ (ℤ × ℤ) where
  toFun p := (-p.1, p.2)
  invFun p := (-p.1, p.2)
  left_inv p := by simp
  right_inv p := by simp
  map_add' p q := by ext <;> simp [add_comm]

theorem reflectXEquiv_def (p : ℤ × ℤ) : reflectXEquiv p = (-p.1, p.2) :=
  rfl

@[simp, grind =]
theorem reflectXEquiv_apply (p : ℤ × ℤ) : reflectXEquiv p = (-p.1, p.2) :=
  rfl

@[simp]
theorem reflectXEquiv_symm : reflectXEquiv.symm = reflectXEquiv :=
  rfl

/-- Vertical coordinate reflection $(x, y) \mapsto (x, -y)$ as an additive automorphism of
$\mathbb{Z}^2$. -/
def reflectYEquiv : (ℤ × ℤ) ≃+ (ℤ × ℤ) where
  toFun p := (p.1, -p.2)
  invFun p := (p.1, -p.2)
  left_inv p := by simp
  right_inv p := by simp
  map_add' p q := by ext <;> simp [add_comm]

theorem reflectYEquiv_def (p : ℤ × ℤ) : reflectYEquiv p = (p.1, -p.2) :=
  rfl

@[simp, grind =]
theorem reflectYEquiv_apply (p : ℤ × ℤ) : reflectYEquiv p = (p.1, -p.2) :=
  rfl

@[simp]
theorem reflectYEquiv_symm : reflectYEquiv.symm = reflectYEquiv :=
  rfl

/-- Diagonal coordinate reflection $(x, y) \mapsto (y, x)$ as an additive automorphism of
$\mathbb{Z}^2$. -/
def swapXYEquiv : (ℤ × ℤ) ≃+ (ℤ × ℤ) where
  toFun p := (p.2, p.1)
  invFun p := (p.2, p.1)
  left_inv p := by simp
  right_inv p := by simp
  map_add' _ _ := rfl

theorem swapXYEquiv_def (p : ℤ × ℤ) : swapXYEquiv p = (p.2, p.1) :=
  rfl

@[simp, grind =]
theorem swapXYEquiv_apply (p : ℤ × ℤ) : swapXYEquiv p = (p.2, p.1) :=
  rfl

@[simp]
theorem swapXYEquiv_symm : swapXYEquiv.symm = swapXYEquiv :=
  rfl

/-- Counterclockwise $90^\circ$ lattice rotation $(x, y) \mapsto (-y, x)$ as an additive
automorphism of $\mathbb{Z}^2$. -/
def rot90Equiv : (ℤ × ℤ) ≃+ (ℤ × ℤ) where
  toFun p := (-p.2, p.1)
  invFun p := (p.2, -p.1)
  left_inv p := by simp
  right_inv p := by simp
  map_add' p q := by ext <;> simp [add_comm]

theorem rot90Equiv_def (p : ℤ × ℤ) : rot90Equiv p = (-p.2, p.1) :=
  rfl

@[simp, grind =]
theorem rot90Equiv_apply (p : ℤ × ℤ) : rot90Equiv p = (-p.2, p.1) :=
  rfl

@[simp, grind =]
theorem rot90Equiv_symm_apply (p : ℤ × ℤ) : rot90Equiv.symm p = (p.2, -p.1) :=
  rfl

private lemma rot90Equiv_eq_trans : rot90Equiv = swapXYEquiv.trans reflectXEquiv := by
  ext p <;> rfl

private lemma reflectYEquiv_eq_trans :
    reflectYEquiv = (swapXYEquiv.trans reflectXEquiv).trans swapXYEquiv := by
  ext p <;> rfl

/-- `vonNeumannMask` is invariant under horizontal reflection `reflectXEquiv`. -/
theorem maskInvariantUnder_vonNeumannMask_reflectX :
    MaskInvariantUnder vonNeumannMask reflectXEquiv := by
  rw [maskInvariantUnder_iff]
  rintro ⟨x, y⟩
  simp only [reflectXEquiv_apply, mem_vonNeumannMask_iff, Prod.mk.injEq]
  omega

/-- `vonNeumannMask` is invariant under diagonal coordinate swap `swapXYEquiv`. -/
theorem maskInvariantUnder_vonNeumannMask_swapXY :
    MaskInvariantUnder vonNeumannMask swapXYEquiv := by
  rw [maskInvariantUnder_iff]
  rintro ⟨x, y⟩
  simp only [swapXYEquiv_apply, mem_vonNeumannMask_iff, Prod.mk.injEq]
  omega

/-- `vonNeumannMask` is invariant under $90^\circ$ rotation `rot90Equiv`. -/
theorem maskInvariantUnder_vonNeumannMask_rot90 :
    MaskInvariantUnder vonNeumannMask rot90Equiv := by
  rw [rot90Equiv_eq_trans]
  exact maskInvariantUnder_vonNeumannMask_swapXY.trans maskInvariantUnder_vonNeumannMask_reflectX

/-- `vonNeumannMask` is invariant under vertical reflection `reflectYEquiv`. -/
theorem maskInvariantUnder_vonNeumannMask_reflectY :
    MaskInvariantUnder vonNeumannMask reflectYEquiv := by
  rw [reflectYEquiv_eq_trans]
  exact (maskInvariantUnder_vonNeumannMask_swapXY.trans
    maskInvariantUnder_vonNeumannMask_reflectX).trans maskInvariantUnder_vonNeumannMask_swapXY

/-- `diagNeumannMask` is invariant under horizontal reflection `reflectXEquiv`. -/
theorem maskInvariantUnder_diagNeumannMask_reflectX :
    MaskInvariantUnder diagNeumannMask reflectXEquiv := by
  rw [maskInvariantUnder_iff]
  rintro ⟨x, y⟩
  simp only [reflectXEquiv_apply, mem_diagNeumannMask_iff, Prod.mk.injEq]
  omega

/-- `diagNeumannMask` is invariant under diagonal coordinate swap `swapXYEquiv`. -/
theorem maskInvariantUnder_diagNeumannMask_swapXY :
    MaskInvariantUnder diagNeumannMask swapXYEquiv := by
  rw [maskInvariantUnder_iff]
  rintro ⟨x, y⟩
  simp only [swapXYEquiv_apply, mem_diagNeumannMask_iff, Prod.mk.injEq]
  omega

/-- `diagNeumannMask` is invariant under $90^\circ$ rotation `rot90Equiv`. -/
theorem maskInvariantUnder_diagNeumannMask_rot90 :
    MaskInvariantUnder diagNeumannMask rot90Equiv := by
  rw [rot90Equiv_eq_trans]
  exact maskInvariantUnder_diagNeumannMask_swapXY.trans maskInvariantUnder_diagNeumannMask_reflectX

/-- `diagNeumannMask` is invariant under vertical reflection `reflectYEquiv`. -/
theorem maskInvariantUnder_diagNeumannMask_reflectY :
    MaskInvariantUnder diagNeumannMask reflectYEquiv := by
  rw [reflectYEquiv_eq_trans]
  exact (maskInvariantUnder_diagNeumannMask_swapXY.trans
    maskInvariantUnder_diagNeumannMask_reflectX).trans maskInvariantUnder_diagNeumannMask_swapXY

/-- `mooreMask` is invariant under horizontal reflection `reflectXEquiv`. -/
theorem maskInvariantUnder_mooreMask_reflectX :
    MaskInvariantUnder mooreMask reflectXEquiv := by
  rw [maskInvariantUnder_iff]
  rintro ⟨x, y⟩
  simp only [reflectXEquiv_apply, mem_mooreMask_iff, ne_eq, Prod.mk.injEq]
  omega

/-- `mooreMask` is invariant under diagonal coordinate swap `swapXYEquiv`. -/
theorem maskInvariantUnder_mooreMask_swapXY :
    MaskInvariantUnder mooreMask swapXYEquiv := by
  rw [maskInvariantUnder_iff]
  rintro ⟨x, y⟩
  simp only [swapXYEquiv_apply, mem_mooreMask_iff, ne_eq, Prod.mk.injEq]
  omega

/-- `mooreMask` is invariant under $90^\circ$ rotation `rot90Equiv`. -/
theorem maskInvariantUnder_mooreMask_rot90 :
    MaskInvariantUnder mooreMask rot90Equiv := by
  rw [rot90Equiv_eq_trans]
  exact maskInvariantUnder_mooreMask_swapXY.trans maskInvariantUnder_mooreMask_reflectX

/-- `mooreMask` is invariant under vertical reflection `reflectYEquiv`. -/
theorem maskInvariantUnder_mooreMask_reflectY :
    MaskInvariantUnder mooreMask reflectYEquiv := by
  rw [reflectYEquiv_eq_trans]
  exact (maskInvariantUnder_mooreMask_swapXY.trans
    maskInvariantUnder_mooreMask_reflectX).trans maskInvariantUnder_mooreMask_swapXY

/-- `pointSeed` is invariant under every additive lattice automorphism $\gamma$, since
$\gamma(0, 0) = (0, 0)$. -/
theorem configInvariantUnder_pointSeed (γ : (ℤ × ℤ) ≃+ (ℤ × ℤ)) :
    ConfigInvariantUnder pointSeed γ := by
  rw [configInvariantUnder_iff]
  intro p
  have h0 : γ p = (0, 0) ↔ p = (0, 0) := map_eq_zero_iff γ γ.injective
  simp only [pointSeed_apply, h0]

/-- `pointSeed` is invariant under `reflectXEquiv`. -/
theorem configInvariantUnder_pointSeed_reflectX :
    ConfigInvariantUnder pointSeed reflectXEquiv :=
  configInvariantUnder_pointSeed reflectXEquiv

/-- `pointSeed` is invariant under `reflectYEquiv`. -/
theorem configInvariantUnder_pointSeed_reflectY :
    ConfigInvariantUnder pointSeed reflectYEquiv :=
  configInvariantUnder_pointSeed reflectYEquiv

/-- `pointSeed` is invariant under `swapXYEquiv`. -/
theorem configInvariantUnder_pointSeed_swapXY :
    ConfigInvariantUnder pointSeed swapXYEquiv :=
  configInvariantUnder_pointSeed swapXYEquiv

/-- `pointSeed` is invariant under `rot90Equiv`. -/
theorem configInvariantUnder_pointSeed_rot90 :
    ConfigInvariantUnder pointSeed rot90Equiv :=
  configInvariantUnder_pointSeed rot90Equiv

/-- `mooreSeed` is invariant under horizontal reflection `reflectXEquiv`. -/
theorem configInvariantUnder_mooreSeed_reflectX :
    ConfigInvariantUnder mooreSeed reflectXEquiv := by
  rw [configInvariantUnder_iff]
  rintro ⟨x, y⟩
  simp only [reflectXEquiv_apply, mooreSeed_apply]
  congr 1
  exact propext (by omega)

/-- `mooreSeed` is invariant under diagonal coordinate swap `swapXYEquiv`. -/
theorem configInvariantUnder_mooreSeed_swapXY :
    ConfigInvariantUnder mooreSeed swapXYEquiv := by
  rw [configInvariantUnder_iff]
  rintro ⟨x, y⟩
  simp only [swapXYEquiv_apply, mooreSeed_apply]
  congr 1
  exact propext (by omega)

/-- `mooreSeed` is invariant under $90^\circ$ rotation `rot90Equiv`. -/
theorem configInvariantUnder_mooreSeed_rot90 :
    ConfigInvariantUnder mooreSeed rot90Equiv := by
  rw [rot90Equiv_eq_trans]
  exact configInvariantUnder_mooreSeed_swapXY.trans configInvariantUnder_mooreSeed_reflectX

/-- `mooreSeed` is invariant under vertical reflection `reflectYEquiv`. -/
theorem configInvariantUnder_mooreSeed_reflectY :
    ConfigInvariantUnder mooreSeed reflectYEquiv := by
  rw [reflectYEquiv_eq_trans]
  exact (configInvariantUnder_mooreSeed_swapXY.trans
    configInvariantUnder_mooreSeed_reflectX).trans configInvariantUnder_mooreSeed_swapXY

/-- **Discrete Minkowski envelope bound**: for any mask $M$, modulus schedule $k$, initial seed
$u_0$, and step $t$, the support $\mathrm{supp}(u_t)$ is contained in
$\mathrm{supp}(u_0) + t \cdot ((-M) \cup \{0\})$. -/
theorem support_evolve_subset_minkowski (M : Finset (ℤ × ℤ)) (k : ℕ → ℕ) (u₀ : ℤ × ℤ → ℕ)
    (t : ℕ) :
    Function.support (evolve M k u₀ t) ⊆
      Function.support u₀ + t • (-(M : Set (ℤ × ℤ)) ∪ {0}) := by
  induction t with
  | zero =>
    have h0 : (0 : ℕ) • (-(M : Set (ℤ × ℤ)) ∪ {0}) = (0 : Set (ℤ × ℤ)) := zero_nsmul _
    rw [evolve_zero, h0, add_zero]
  | succ n ih =>
    rw [evolve_succ, succ_nsmul, ← add_assoc]
    exact (support_modularStep_subset M (k (n + 1)) (evolve M k u₀ n)).trans
      (Set.add_subset_add_right ih)

/-- **Shape inheritance (convex-hull Minkowski envelope)**: the real convex hull of
$\mathrm{supp}(u_t)$ in $\mathbb{R}^2$ is contained in the Minkowski sum of
$\mathrm{conv}(\mathrm{supp}(u_0))$ and $t \cdot \mathrm{conv}((-M) \cup \{0\})$. -/
theorem convexHull_support_evolve_subset (M : Finset (ℤ × ℤ)) (k : ℕ → ℕ) (u₀ : ℤ × ℤ → ℕ)
    (t : ℕ) :
    convexHull ℝ (Convex.intPairToReal '' Function.support (evolve M k u₀ t)) ⊆
      convexHull ℝ (Convex.intPairToReal '' Function.support u₀) +
        (t : ℝ) • convexHull ℝ (Convex.intPairToReal '' (-(M : Set (ℤ × ℤ)) ∪ {0})) := by
  set W : Set (ℤ × ℤ) := -(M : Set (ℤ × ℤ)) ∪ {0}
  set K : Set (ℝ × ℝ) := convexHull ℝ (Convex.intPairToReal '' W)
  have h0W : (0 : ℤ × ℤ) ∈ W := Or.inr rfl
  have hK_ne : K.Nonempty :=
    ⟨0, subset_convexHull ℝ _ ⟨0, h0W, map_zero Convex.intPairToReal⟩⟩
  have hK_conv : Convex ℝ K := convex_convexHull ℝ _
  have hW_sub : Convex.intPairToReal '' (t • W) ⊆ (t : ℝ) • K := by
    induction t with
    | zero =>
      have h0 : (0 : ℕ) • W = ({0} : Set (ℤ × ℤ)) := zero_nsmul W
      rw [h0, Set.image_singleton, map_zero, Nat.cast_zero, Set.zero_smul_set hK_ne]
      exact subset_rfl
    | succ n ih =>
      rw [succ_nsmul, Set.image_add, Nat.cast_add, Nat.cast_one,
        hK_conv.add_smul (Nat.cast_nonneg n) zero_le_one, one_smul]
      exact Set.add_subset_add ih (subset_convexHull ℝ _)
  have hRHS_conv :
      Convex ℝ (convexHull ℝ (Convex.intPairToReal '' Function.support u₀) + (t : ℝ) • K) :=
    (convex_convexHull ℝ _).add (hK_conv.smul (t : ℝ))
  refine convexHull_min ?_ hRHS_conv
  calc
    Convex.intPairToReal '' Function.support (evolve M k u₀ t)
      ⊆ Convex.intPairToReal '' (Function.support u₀ + t • W) :=
        Set.image_mono (support_evolve_subset_minkowski M k u₀ t)
    _ = Convex.intPairToReal '' Function.support u₀ + Convex.intPairToReal '' (t • W) :=
        Set.image_add Convex.intPairToReal
    _ ⊆ convexHull ℝ (Convex.intPairToReal '' Function.support u₀) + (t : ℝ) • K :=
        Set.add_subset_add (subset_convexHull ℝ _) hW_sub

end SymmetryAndGeometry

/-! ### Divisor Projection, Chinese Remainder Decomposition, and Insertion Collapse -/

section DivisorCRTAndInsertions

private lemma maskLaplacian_modEq_of_mod_eq {M : Finset (ℤ × ℤ)} {u₁ u₂ : ℤ × ℤ → ℕ} {d : ℕ}
    (h : ∀ q, u₁ q % d = u₂ q % d) (p : ℤ × ℤ) :
    maskLaplacian M u₁ p ≡ maskLaplacian M u₂ p [ZMOD (d : ℤ)] := by
  have hf : (fun q ↦ (u₁ q : ZMod d)) = (fun q ↦ (u₂ q : ZMod d)) :=
    funext fun q ↦ (ZMod.natCast_eq_natCast_iff (u₁ q) (u₂ q) d).mpr (h q)
  rw [← ZMod.intCast_eq_intCast_iff, ← laplacianEnd_zmod_natCast, ← laplacianEnd_zmod_natCast, hf]

/-- Whenever $0 < d$ divides every active modulus $k_1, \ldots, k_t > 0$, reducing the trajectory
`evolve M k u₀ t` modulo $d$ agrees at every step $t \ge 0$ with reducing
`evolve M (constSchedule d) u₀ t` modulo $d$. -/
theorem evolve_mod_eq_evolve_constSchedule_mod {M : Finset (ℤ × ℤ)} {k : ℕ → ℕ} {d : ℕ}
    (hd : 0 < d) (u₀ : ℤ × ℤ → ℕ) {t : ℕ}
    (hk : ∀ s, 1 ≤ s → s ≤ t → 0 < k s ∧ d ∣ k s) (p : ℤ × ℤ) :
    evolve M k u₀ t p % d = evolve M (constSchedule d) u₀ t p % d := by
  induction t generalizing p with
  | zero => simp
  | succ n ih =>
    have ih' : ∀ q, evolve M k u₀ n q % d = evolve M (constSchedule d) u₀ n q % d :=
      fun q ↦ ih (fun s hs1 hsn ↦ hk s hs1 (Nat.le_succ_of_le hsn)) q
    obtain ⟨hk_pos, hk_dvd⟩ := hk (n + 1) (by omega) (le_refl _)
    have hL : maskLaplacian M (evolve M k u₀ n) p ≡
        maskLaplacian M (evolve M (constSchedule d) u₀ n) p [ZMOD (d : ℤ)] :=
      maskLaplacian_modEq_of_mod_eq ih' p
    rw [evolve_succ, evolve_succ, constSchedule_apply, modularStep_apply, modularStep_apply,
      modRep_mod_of_dvd _ hd hk_pos hk_dvd, Nat.mod_eq_of_lt (modRep_lt _ hd)]
    exact (eq_modRep_iff hd).mpr ⟨modRep_lt _ hd, (intCast_modRep_modEq _ hd).trans hL⟩

/-- **Divisor projection**: for $0 < d$ and $t \ge 1$, if every modulus $k_s$ ($1 \le s \le t$) is
positive and divisible by $d$, then `evolve M k u₀ t p % d = evolve M (constSchedule d) u₀ t p`. -/
theorem evolve_mod_eq_constSchedule_of_dvd {M : Finset (ℤ × ℤ)} {k : ℕ → ℕ} {d : ℕ}
    (hd : 0 < d) (u₀ : ℤ × ℤ → ℕ) {t : ℕ} (ht : 1 ≤ t)
    (hk : ∀ s, 1 ≤ s → s ≤ t → 0 < k s ∧ d ∣ k s) (p : ℤ × ℤ) :
    evolve M k u₀ t p % d = evolve M (constSchedule d) u₀ t p := by
  have hlt : evolve M (constSchedule d) u₀ t p < d := by
    simpa only [constSchedule_apply] using
      evolve_lt (M := M) (k := constSchedule d) (u₀ := u₀) ht
        (by rw [constSchedule_apply]; exact hd) p
  rw [evolve_mod_eq_evolve_constSchedule_mod hd u₀ hk p, Nat.mod_eq_of_lt hlt]

/-- `ZMod d` divisor projection valid at all times $t \ge 0$ when every active modulus $k_s$
($1 \le s \le t$) is positive and divisible by $d$. -/
theorem zmod_evolve_eq_constSchedule_of_dvd (M : Finset (ℤ × ℤ)) {k : ℕ → ℕ} (d : ℕ) [NeZero d]
    (u₀ : ℤ × ℤ → ℕ) (t : ℕ) (hk : ∀ s, 1 ≤ s → s ≤ t → 0 < k s ∧ d ∣ k s) (p : ℤ × ℤ) :
    ((evolve M k u₀ t p : ℕ) : ZMod d) =
      ((evolve M (constSchedule d) u₀ t p : ℕ) : ZMod d) := by
  rw [ZMod.natCast_eq_natCast_iff]
  exact evolve_mod_eq_evolve_constSchedule_mod (NeZero.pos d) u₀ hk p

/-- **Chinese Remainder Theorem trajectory decomposition**: for coprime nonzero moduli $m$ and $n$,
`ZMod.chineseRemainder` carries the $[m n]^\infty$ trajectory at every step $t$ to the pair of
independent $[m]^\infty$ and $[n]^\infty$ trajectories. -/
theorem chineseRemainder_evolve_constSchedule (M : Finset (ℤ × ℤ)) {m n : ℕ} [NeZero m]
    [NeZero n] (hmn : Nat.Coprime m n) (u₀ : ℤ × ℤ → ℕ) (t : ℕ) (p : ℤ × ℤ) :
    ZMod.chineseRemainder hmn ((evolve M (constSchedule (m * n)) u₀ t p : ℕ) : ZMod (m * n)) =
      (((evolve M (constSchedule m) u₀ t p : ℕ) : ZMod m),
        ((evolve M (constSchedule n) u₀ t p : ℕ) : ZMod n)) := by
  have hpos : 0 < m * n := Nat.mul_pos (NeZero.pos m) (NeZero.pos n)
  rw [map_natCast]
  refine Prod.ext ?_ ?_
  · exact zmod_evolve_eq_constSchedule_of_dvd M m u₀ t
      (fun s _ _ ↦ ⟨by rw [constSchedule_apply]; exact hpos,
        by rw [constSchedule_apply]; exact dvd_mul_right m n⟩) p
  · exact zmod_evolve_eq_constSchedule_of_dvd M n u₀ t
      (fun s _ _ ↦ ⟨by rw [constSchedule_apply]; exact hpos,
        by rw [constSchedule_apply]; exact dvd_mul_left n m⟩) p

/-- For coprime positive moduli $m$ and $n$ and every positive step $t \ge 1$, the support of the
constant-modulus evolution under $[m n]^\infty$ is the union of the supports under $[m]^\infty$ and
$[n]^\infty$. -/
theorem support_evolve_constSchedule_mul_coprime (M : Finset (ℤ × ℤ)) {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hmn : Nat.Coprime m n) (u₀ : ℤ × ℤ → ℕ) {t : ℕ} (ht : 1 ≤ t) :
    Function.support (evolve M (constSchedule (m * n)) u₀ t) =
      Function.support (evolve M (constSchedule m) u₀ t) ∪
        Function.support (evolve M (constSchedule n) u₀ t) := by
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero n := ⟨hn.ne'⟩
  have hmn_pos : 0 < m * n := Nat.mul_pos hm hn
  ext p
  have hlt_mn : evolve M (constSchedule (m * n)) u₀ t p < m * n := by
    simpa only [constSchedule_apply] using
      evolve_lt (M := M) (k := constSchedule (m * n)) (u₀ := u₀) ht
        (by rw [constSchedule_apply]; exact hmn_pos) p
  have hlt_m : evolve M (constSchedule m) u₀ t p < m := by
    simpa only [constSchedule_apply] using
      evolve_lt (M := M) (k := constSchedule m) (u₀ := u₀) ht
        (by rw [constSchedule_apply]; exact hm) p
  have hlt_n : evolve M (constSchedule n) u₀ t p < n := by
    simpa only [constSchedule_apply] using
      evolve_lt (M := M) (k := constSchedule n) (u₀ := u₀) ht
        (by rw [constSchedule_apply]; exact hn) p
  rw [Set.mem_union, Function.mem_support, Function.mem_support, Function.mem_support,
    ← zmod_natCast_ne_zero_iff_of_lt hlt_mn, ← zmod_natCast_ne_zero_iff_of_lt hlt_m,
    ← zmod_natCast_ne_zero_iff_of_lt hlt_n]
  have hcrt := chineseRemainder_evolve_constSchedule M hmn u₀ t p
  rw [← (ZMod.chineseRemainder hmn).map_ne_zero_iff, hcrt]
  simp only [ne_eq, Prod.mk_eq_zero, not_and_or]

/-- **Composite modulus $6 = 2 \cdot 3$ support decomposition**: for every $t \ge 1$, the support
under $[6]^\infty$ equals the union of the binary $[2]^\infty$ and ternary $[3]^\infty$ supports. -/
theorem support_evolve_constSchedule_six (M : Finset (ℤ × ℤ)) (u₀ : ℤ × ℤ → ℕ)
    {t : ℕ} (ht : 1 ≤ t) :
    Function.support (evolve M (constSchedule 6) u₀ t) =
      Function.support (evolve M (constSchedule 2) u₀ t) ∪
        Function.support (evolve M (constSchedule 3) u₀ t) := by
  change Function.support (evolve M (constSchedule (2 * 3)) u₀ t) = _
  exact support_evolve_constSchedule_mul_coprime M (by decide) (by decide) (by decide) u₀ ht

/-- **Effective-seed replacement for $\eta_k$**: after the single non-binary insertion at $t = 2$,
all subsequent steps $2 + r$ evolve purely under the binary schedule $[2]^\infty$ from the
post-insertion configuration $u_2$. -/
theorem evolve_singleInsertSchedule_add_two (M : Finset (ℤ × ℤ)) (k : ℕ) (u₀ : ℤ × ℤ → ℕ)
    (r : ℕ) :
    evolve M (singleInsertSchedule k) u₀ (2 + r) =
      evolve M (constSchedule 2) (evolve M (singleInsertSchedule k) u₀ 2) r := by
  rw [evolve_add]
  refine evolve_congr_schedule fun s hs1 _ ↦ ?_
  rw [singleInsertSchedule_of_three_le (by omega), constSchedule_apply]

/-- General even-schedule binary collapse: if every modulus $k_1, \ldots, k_t$ is positive and even,
and either $t = 0$ or $k_t = 2$, then the configuration at step $t$ coincides identically with pure
binary evolution $[2]^\infty$. -/
theorem evolve_eq_constSchedule_two_of_even_schedule {M : Finset (ℤ × ℤ)} {k : ℕ → ℕ}
    (u₀ : ℤ × ℤ → ℕ) {t : ℕ}
    (hk : ∀ s, 1 ≤ s → s ≤ t → 0 < k s ∧ 2 ∣ k s) (hbin : t = 0 ∨ k t = 2) :
    evolve M k u₀ t = evolve M (constSchedule 2) u₀ t := by
  rcases eq_or_ne t 0 with rfl | ht0
  · rfl
  · have ht1 : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr ht0
    have hkt : k t = 2 := hbin.resolve_left ht0
    ext p
    have hlt : evolve M k u₀ t p < 2 := by
      have hlt' := evolve_lt (M := M) (k := k) (u₀ := u₀) ht1 (by omega) p
      omega
    rw [← Nat.mod_eq_of_lt hlt]
    exact evolve_mod_eq_constSchedule_of_dvd (by decide) u₀ ht1 hk p

/-- **Even single-insertion collapse**: for any positive even modulus $k$ ($2 \mid k$), the
single-insertion schedule $\eta_k = (2, k, 2, 2, \ldots)$ produces the exact same configuration as
$[2]^\infty$ at every step $t \neq 2$ (zero binary-clock phase shift). -/
theorem evolve_singleInsertSchedule_eq_constSchedule_two_of_even {k : ℕ} (hk0 : 0 < k)
    (hk2 : 2 ∣ k) (M : Finset (ℤ × ℤ)) (u₀ : ℤ × ℤ → ℕ) {t : ℕ} (ht : t ≠ 2) :
    evolve M (singleInsertSchedule k) u₀ t = evolve M (constSchedule 2) u₀ t := by
  refine evolve_eq_constSchedule_two_of_even_schedule u₀ (fun s _ _ ↦ ?_) ?_
  · rw [singleInsertSchedule_def]
    split_ifs
    · exact ⟨hk0, hk2⟩
    · exact ⟨by decide, dvd_rfl⟩
  · rcases eq_or_ne t 0 with rfl | ht0
    · exact Or.inl rfl
    · right
      rw [singleInsertSchedule_def, ite_eq_right ht]

/-- **Even periodic-insertion collapse**: for any positive even modulus $k$ ($2 \mid k$) and tail
length $s$, the periodic schedule $\sigma_{k, s} = [2, k, 2^s]^\infty$ coincides identically with
pure binary evolution $[2]^\infty$ at $t = 0$ and at every binary step
$(t - 1) \bmod (s + 2) \neq 1$. -/
theorem evolve_periodicInsertSchedule_eq_constSchedule_two_of_even {k : ℕ} (hk0 : 0 < k)
    (hk2 : 2 ∣ k) (s : ℕ) (M : Finset (ℤ × ℤ)) (u₀ : ℤ × ℤ → ℕ) {t : ℕ}
    (hbin : t = 0 ∨ (t - 1) % (s + 2) ≠ 1) :
    evolve M (periodicInsertSchedule k s) u₀ t = evolve M (constSchedule 2) u₀ t := by
  refine evolve_eq_constSchedule_two_of_even_schedule u₀ (fun j hj1 _ ↦ ?_) ?_
  · rw [periodicInsertSchedule_eq_ite k s hj1]
    split_ifs
    · exact ⟨hk0, hk2⟩
    · exact ⟨by decide, dvd_rfl⟩
  · rcases eq_or_ne t 0 with rfl | ht0
    · exact Or.inl rfl
    · right
      have hne : (t - 1) % (s + 2) ≠ 1 := hbin.resolve_left ht0
      rw [periodicInsertSchedule_eq_ite k s (Nat.one_le_iff_ne_zero.mpr ht0), ite_eq_right hne]

end DivisorCRTAndInsertions

end ModularLaplacian
