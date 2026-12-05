module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Frembs, Giovanni Natale, Christopher
   S. P. Wever, Philipp A. Hoehn, "An algebraically closed family of informational n-qubit
   purity invariants", arXiv:2607.24987 (v1), https://arxiv.org/abs/2607.24987. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_24987.PuritySet

/-!
# Algebraic Closure, Arf Invariant, Maximal Abelian Bounds, and Constant Commutants

Formalizes the quadratic refinement property of $\varphi$, the Gauss sum / Arf invariant formula
and its Clifford-generator invariance, non-existence of maximal Abelian subgroups inside $J$,
constant commutant cardinalities for $J$ and $L$, and the algebraic closure relations for
`arXiv:2607.24987v1`.

## Main declarations
- `GenPurityData.phiZeroOne_add`, `GenPurityData.phiSign_add`: quadratic refinement and sign
  multiplicativity identities.
- `IsSympBasis`, `GenPurityData.gaussSum_eq_of_isSympBasis`, `GenPurityData.gaussSum_eq`,
  `GenPurityData.arfSum_swap`, `GenPurityData.arfSum_hadamard`, `GenPurityData.arfSum_phase`,
  `GenPurityData.arfSum_cnot`: Gauss sum $\Delta(\phi) = -2^n$ and Arf-sum gate invariance.
- `GenPurityData.no_maxAbelian_subset`, `GenPurityData.finrank_le_sub_one_of_isAbelianSubgroup`,
  `GenPurityData.inter_maxAbelian`, `GenPurityData.finrank_inter_maxAbelian`: maximal Abelian
  exclusion and universal $(n-1)$-dimensional intersection property.
- `GenPurityData.card_subsetCommutant_finsetJ_of_mem_setJ`,
  `GenPurityData.card_subsetCommutant_finsetL_of_mem_setJ`,
  `GenPurityData.card_subsetCommutant_finsetJ_of_mem_setL`,
  `GenPurityData.card_subsetCommutant_finsetL_of_mem_setL`,
  `GenPurityData.commutant_card_independent`: constant commutant cardinalities.
- `GenPurityData.setAntiComm_setJ_setJ`, `GenPurityData.setAntiComm_setJ_setL`,
  `GenPurityData.setAntiComm_setL_setL`, `GenPurityData.setComm_setJ_setJ`,
  `GenPurityData.setComm_setJ_setL`, `GenPurityData.setComm_setL_setL`: algebraic closure laws.

## Source correspondence
- `\label{lm: algebraic closure}` (`ExplicitConstruction.tex:86-100`,
  `App-ProofAlgebraicClosure.tex:3-106`): `GenPurityData.setAntiComm_setJ_setJ`,
  `GenPurityData.setAntiComm_setJ_setL`, `GenPurityData.setAntiComm_setL_setL`,
  `GenPurityData.setComm_setJ_setJ`, `GenPurityData.setComm_setJ_setL`,
  `GenPurityData.setComm_setL_setL`, `GenPurityData.setComm_setJ_setJ_of_eq_one`,
  `GenPurityData.setComm_setJ_setL_of_eq_one`, `GenPurityData.setAntiComm_jCircle_of_eq_two`,
  `GenPurityData.setAntiComm_jCircle_of_three_le`,
  `GenPurityData.setAntiComm_distinct_jCircle_of_three_le`.
- `\label{lm: no max ab subgroup}` (`ExplicitConstruction.tex:124-126`,
  `App-ProofNoMaxAbelianSubgroups.tex:3-39`): `GenPurityData.no_maxAbelian_subset`,
  `GenPurityData.finrank_le_sub_one_of_isAbelianSubgroup`.
- `\label{lm: constant commutants}` (`ExplicitConstruction.tex:148-150`,
  `App-ProofConstantCommutants.tex:3-40`): `GenPurityData.commutant_card_independent` and exact
  subset-commutant cardinality theorems.

## Formalization Notes
- `ExplicitConstruction.tex:95` and `App-ProofAlgebraicClosure.tex:11` state $[J, L] = J$ for
  $n \ge 2$; because no two anti-commuting Pauli operators have product proportional to $\mathbf{1}$
  while $\mathbf{1} \in J$, the exact identity is $[J, L] = J^\circ = J \setminus \{\mathbf{1}\}$
  (`GenPurityData.setComm_setJ_setL`, counterexample `GenPurityData.setComm_setJ_setL_ne_setJ`).
- `App-ProofAlgebraicClosure.tex:93, 106` states $\{J^\circ, J^\circ\} = J^\circ$ for $n \ge 3$;
  diagonal pairs $\{P, P\} = \mathbf{1}$ yield $\{J^\circ, J^\circ\} = J$
  (`GenPurityData.setAntiComm_jCircle_of_three_le`, counterexample
  `GenPurityData.setAntiComm_jCircle_ne_jCircle`), whereas restricting to distinct commuting pairs
  $P \neq Q \in J^\circ$ gives $J^\circ$ (`GenPurityData.setAntiComm_distinct_jCircle_of_three_le`).
-/

public section

namespace Papers.arxiv_2607_24987

/-! ### Private ZMod 2, symplectic sum, and duality helpers -/

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by fin_cases x <;> decide

private lemma sympVec_add_self {n : ℕ} (v : SympVec n) : v + v = 0 := by
  ext i <;> exact zmod2_add_self _

private lemma sympVec_add_eq_zero_iff {n : ℕ} (u v : SympVec n) : u + v = 0 ↔ u = v := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ sympVec_add_self u⟩
  have h1 : u + v + v = v := by rw [h, zero_add]
  rwa [add_assoc, sympVec_add_self, add_zero] at h1

private lemma neg_one_pow_zmod2_add (x y : ZMod 2) :
    (-1 : ℤ) ^ (x + y).val = (-1 : ℤ) ^ x.val * (-1 : ℤ) ^ y.val := by
  fin_cases x <;> fin_cases y <;> decide

private lemma neg_one_pow_zmod2_pair (x y : ZMod 2) :
    (1 : ℤ) + (-1 : ℤ) ^ x.val + (-1 : ℤ) ^ y.val -
      (-1 : ℤ) ^ x.val * (-1 : ℤ) ^ y.val = 2 * (-1 : ℤ) ^ (x * y).val := by
  fin_cases x <;> fin_cases y <;> decide

private lemma sympOmega_sum_left {n : ℕ} {ι : Type*} (s : Finset ι) (g : ι → SympVec n)
    (v : SympVec n) : sympOmega (∑ i ∈ s, g i) v = ∑ i ∈ s, sympOmega (g i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, sympOmega_add_left, ih, Finset.sum_insert ha]

private lemma sympOmega_sum_right {n : ℕ} {ι : Type*} (u : SympVec n) (s : Finset ι)
    (g : ι → SympVec n) : sympOmega u (∑ i ∈ s, g i) = ∑ i ∈ s, sympOmega u (g i) := by
  rw [sympOmega_comm, sympOmega_sum_left]
  exact Finset.sum_congr rfl fun i _ ↦ sympOmega_comm (g i) u

private lemma sympVec_sum_basis_decomp {n : ℕ} (u : SympVec n) :
    u = ∑ i : Fin n, (u.1 i • (Pi.single i 1, (0 : PauliVec n)) +
      u.2 i • ((0 : PauliVec n), Pi.single i 1)) := by
  ext j <;> simp only [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
    mul_zero, add_zero, zero_add] <;>
    rw [Finset.sum_eq_single j (fun x _ hx ↦ by simp [Pi.single_eq_of_ne hx.symm])
      (fun h ↦ (h (Finset.mem_univ j)).elim)] <;> simp

private lemma exists_sympOmega_repr {n : ℕ} (ℓ : SympVec n →ₗ[ZMod 2] ZMod 2) :
    ∃ v : SympVec n, ∀ u : SympVec n, sympOmega u v = ℓ u := by
  refine ⟨(fun i ↦ ℓ (0, Pi.single i 1), fun i ↦ ℓ (Pi.single i 1, 0)), fun u ↦ ?_⟩
  conv_rhs => rw [sympVec_sum_basis_decomp u]
  rw [map_sum]
  simp only [map_add, map_smul, smul_eq_mul, sympOmega_def, dotProduct, Finset.sum_add_distrib]

private lemma pow_two_mul_sub (n : ℕ) (hn : 1 ≤ n) : 2 ^ n = 2 * 2 ^ (n - 1) := by
  have hn1 : n = (n - 1) + 1 := by omega
  conv_lhs => rw [hn1, pow_succ']

private lemma four_pow_eq (k : ℕ) : 4 ^ k = 2 ^ k * 2 ^ k := by
  rw [show (4 : ℕ) = 2 * 2 by rfl, mul_pow]

/-! ### 1. Quadratic refinement property of $\varphi$ and sign multiplicativity -/

theorem GenPurityData.mem_setL_iff {n : ℕ} (d : GenPurityData n) (w : SympVec n) :
    w ∈ d.setL ↔ w ∉ d.setJ := by
  rw [← d.phiZeroOne_eq_one_iff, ← d.phiZeroOne_eq_zero_iff]
  rcases zmod2_cases (d.phiZeroOne w) with h | h <;> simp [h]

/-- Quadratic refinement identity $\varphi(u + v) = \varphi(u) + \varphi(v) + \omega(u, v)$. -/
theorem GenPurityData.phiZeroOne_add {n : ℕ} (d : GenPurityData n) (u v : SympVec n) :
    d.phiZeroOne (u + v) = d.phiZeroOne u + d.phiZeroOne v + sympOmega u v := by
  obtain ⟨hta₁, htb₁, hu⟩ := d.decomp_spec u
  obtain ⟨hta₂, htb₂, hv⟩ := d.decomp_spec v
  set q₁ := d.decomp u; set q₂ := d.decomp v
  set uA := q₁.1 • d.a + q₁.2.2.1; set uB := q₁.2.1 • d.b + q₁.2.2.2
  set vA := q₂.1 • d.a + q₂.2.2.1; set vB := q₂.2.1 • d.b + q₂.2.2.2
  have huA : uA ∈ d.A := d.A.add_mem (d.A.smul_mem q₁.1 d.ha_mem) (d.htA_le hta₁)
  have huB : uB ∈ d.B := d.B.add_mem (d.B.smul_mem q₁.2.1 d.hb_mem) (d.htB_le htb₁)
  have hvA : vA ∈ d.A := d.A.add_mem (d.A.smul_mem q₂.1 d.ha_mem) (d.htA_le hta₂)
  have hvB : vB ∈ d.B := d.B.add_mem (d.B.smul_mem q₂.2.1 d.hb_mem) (d.htB_le htb₂)
  have huv : u + v = ((q₁.1 + q₂.1) • d.a + (q₁.2.2.1 + q₂.2.2.1)) +
      ((q₁.2.1 + q₂.2.1) • d.b + (q₁.2.2.2 + q₂.2.2.2)) := by
    rw [hu, hv]
    dsimp only [uA, uB, vA, vB]
    rw [add_smul, add_smul]
    abel_nf
  have hphi1 : d.phiZeroOne u = sympOmega uA uB + q₁.1 + q₁.2.1 := by
    conv_lhs => rw [hu]; exact d.phiZeroOne_decomp hta₁ htb₁
  have hphi2 : d.phiZeroOne v = sympOmega vA vB + q₂.1 + q₂.2.1 := by
    conv_lhs => rw [hv]; exact d.phiZeroOne_decomp hta₂ htb₂
  conv_lhs => rw [huv]
  rw [d.phiZeroOne_decomp (d.tA.add_mem hta₁ hta₂) (d.tB.add_mem htb₁ htb₂), hphi1, hphi2]
  have h1 : (q₁.1 + q₂.1) • d.a + (q₁.2.2.1 + q₂.2.2.1) = uA + vA := by
    dsimp only [uA, vA]; rw [add_smul]; abel
  have h2 : (q₁.2.1 + q₂.2.1) • d.b + (q₁.2.2.2 + q₂.2.2.2) = uB + vB := by
    dsimp only [uB, vB]; rw [add_smul]; abel
  rw [h1, h2]
  conv_rhs => rw [hu, hv]
  simp only [sympOmega_add_left, sympOmega_add_right]
  rw [d.hA.abelian huA hvA, d.hB.abelian huB hvB, sympOmega_comm uB vA]; ring

/-- Sign multiplicativity identity $\phi(u + v) = (-1)^{\omega(u, v)} \phi(u) \phi(v)$. -/
theorem GenPurityData.phiSign_add {n : ℕ} (d : GenPurityData n) (u v : SympVec n) :
    d.phiSign (u + v) = (-1 : ℤ) ^ (sympOmega u v).val * d.phiSign u * d.phiSign v := by
  rw [d.phiSign_eq_neg_one_pow, d.phiSign_eq_neg_one_pow, d.phiSign_eq_neg_one_pow,
    d.phiZeroOne_add, neg_one_pow_zmod2_add, neg_one_pow_zmod2_add]; ring

@[simp]
theorem GenPurityData.phiSign_zero {n : ℕ} (d : GenPurityData n) : d.phiSign 0 = 1 := by
  rw [d.phiSign_eq_neg_one_pow, (d.phiZeroOne_eq_zero_iff 0).mpr d.zero_mem_setJ]; rfl

theorem GenPurityData.phiSign_eq_one_iff {n : ℕ} (d : GenPurityData n) (w : SympVec n) :
    d.phiSign w = 1 ↔ w ∈ d.setJ := by
  rw [d.phiSign_eq_neg_one_pow, ← d.phiZeroOne_eq_zero_iff]
  rcases zmod2_cases (d.phiZeroOne w) with h | h <;> rw [h] <;> decide

theorem GenPurityData.phiSign_eq_neg_one_iff {n : ℕ} (d : GenPurityData n) (w : SympVec n) :
    d.phiSign w = -1 ↔ w ∈ d.setL := by
  rw [d.phiSign_eq_neg_one_pow, ← d.phiZeroOne_eq_one_iff]
  rcases zmod2_cases (d.phiZeroOne w) with h | h <;> rw [h] <;> decide

/-! ### 2. Symplectic bases, Gauss sum / Arf invariant, and Clifford generator invariance -/

/-- Gauss sum $\Delta(\phi) = \sum_{w \in \widetilde{\mathcal{P}}_n} \phi(w)$. -/
noncomputable def GenPurityData.gaussSum {n : ℕ} (d : GenPurityData n) : ℤ :=
  ∑ w : SympVec n, d.phiSign w

theorem GenPurityData.gaussSum_def {n : ℕ} (d : GenPurityData n) :
    d.gaussSum = ∑ w : SympVec n, d.phiSign w := by rfl

/-- A pair `(e, f)` of `n`-tuples in `SympVec n` is a symplectic basis when `e` and `f` are
mutually isotropic and satisfy $\omega(e_i, f_j) = \delta_{ij}$. -/
def IsSympBasis {n : ℕ} (e f : Fin n → SympVec n) : Prop :=
  (∀ i j, sympOmega (e i) (e j) = 0) ∧ (∀ i j, sympOmega (f i) (f j) = 0) ∧
  (∀ i j, sympOmega (e i) (f j) = if i = j then 1 else 0)

theorem isSympBasis_iff {n : ℕ} (e f : Fin n → SympVec n) :
    IsSympBasis e f ↔ (∀ i j, sympOmega (e i) (e j) = 0) ∧ (∀ i j, sympOmega (f i) (f j) = 0) ∧
      (∀ i j, sympOmega (e i) (f j) = if i = j then 1 else 0) := Iff.rfl

theorem IsSympBasis.omega_ee {n : ℕ} {e f : Fin n → SympVec n} (h : IsSympBasis e f)
    (i j : Fin n) : sympOmega (e i) (e j) = 0 := h.1 i j
theorem IsSympBasis.omega_ff {n : ℕ} {e f : Fin n → SympVec n} (h : IsSympBasis e f)
    (i j : Fin n) : sympOmega (f i) (f j) = 0 := h.2.1 i j
theorem IsSympBasis.omega_ef {n : ℕ} {e f : Fin n → SympVec n} (h : IsSympBasis e f)
    (i j : Fin n) : sympOmega (e i) (f j) = if i = j then 1 else 0 := h.2.2 i j

private lemma sympBasis_coord_bijective {n : ℕ} {e f : Fin n → SympVec n} (h : IsSympBasis e f) :
    Function.Bijective (fun p : SympVec n ↦ ∑ i : Fin n, (p.1 i • e i + p.2 i • f i)) := by
  refine Finite.injective_iff_bijective.mp fun p q hpq ↦ Prod.ext (funext fun j ↦ ?_)
    (funext fun j ↦ ?_)
  · simpa [sympOmega_sum_left, h.omega_ef, h.omega_ff] using
      congrArg (fun v ↦ sympOmega v (f j)) hpq
  · simpa [sympOmega_sum_right, h.omega_ee, h.omega_ef] using
      congrArg (fun v ↦ sympOmega (e j) v) hpq

private lemma phiSign_sum_pairwise_comm {n : ℕ} {ι : Type*} (d : GenPurityData n)
    (s : Finset ι) (g : ι → SympVec n)
    (hcomm : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → sympOmega (g i) (g j) = 0) :
    d.phiSign (∑ i ∈ s, g i) = ∏ i ∈ s, d.phiSign (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, d.phiSign_add]
    have hω : sympOmega (g a) (∑ i ∈ s, g i) = 0 := by
      rw [sympOmega_sum_right]
      exact Finset.sum_eq_zero fun i hi ↦ hcomm a (Finset.mem_insert_self a s) i
        (Finset.mem_insert_of_mem hi) (fun h ↦ ha (h ▸ hi))
    rw [hω, ZMod.val_zero, pow_zero, one_mul, ih]
    exact fun i hi j hj hij ↦
      hcomm i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij

/-- Gauss sum factorization in any symplectic basis `(e, f)`. -/
theorem GenPurityData.gaussSum_eq_of_isSympBasis {n : ℕ} (d : GenPurityData n)
    {e f : Fin n → SympVec n} (h : IsSympBasis e f) :
    d.gaussSum =
      (2 ^ n : ℤ) * (-1 : ℤ) ^ (∑ i : Fin n, (d.phiZeroOne (e i) * d.phiZeroOne (f i)).val) := by
  rw [d.gaussSum_def]
  let Φ : SympVec n ≃ SympVec n := Equiv.ofBijective _ (sympBasis_coord_bijective h)
  rw [← Equiv.sum_comp Φ]
  have hfac : ∀ p : SympVec n,
      d.phiSign (Φ p) = ∏ i : Fin n, d.phiSign (p.1 i • e i + p.2 i • f i) := fun p ↦ by
    dsimp only [Φ]
    refine phiSign_sum_pairwise_comm d Finset.univ (fun i ↦ p.1 i • e i + p.2 i • f i)
      fun i _ j _ hij ↦ ?_
    rw [sympOmega_add_left, sympOmega_add_right, sympOmega_add_right, sympOmega_smul_left,
      sympOmega_smul_left, sympOmega_smul_left, sympOmega_smul_left, sympOmega_smul_right,
      sympOmega_smul_right, sympOmega_smul_right, sympOmega_smul_right, h.omega_ee i j,
      h.omega_ff i j, h.omega_ef i j, sympOmega_comm (f i) (e j), h.omega_ef j i,
      ite_eq_right hij, ite_eq_right hij.symm]
    simp
  simp_rw [hfac]
  let ψ : (Fin n → ZMod 2 × ZMod 2) ≃ SympVec n :=
    { toFun := fun g ↦ (fun i ↦ (g i).1, fun i ↦ (g i).2)
      invFun := fun p i ↦ (p.1 i, p.2 i), left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [← Equiv.sum_comp ψ]
  change (∑ g : Fin n → ZMod 2 × ZMod 2,
    ∏ i : Fin n, d.phiSign ((g i).1 • e i + (g i).2 • f i)) = _
  rw [(Fintype.prod_sum fun i (ab : ZMod 2 × ZMod 2) ↦ d.phiSign (ab.1 • e i + ab.2 • f i)).symm]
  have hterm : ∀ i : Fin n, (∑ ab : ZMod 2 × ZMod 2, d.phiSign (ab.1 • e i + ab.2 • f i)) =
      2 * (-1 : ℤ) ^ (d.phiZeroOne (e i) * d.phiZeroOne (f i)).val := fun i ↦ by
    rw [Fintype.sum_prod_type]
    have h2 : ∀ g : ZMod 2 → ℤ, ∑ x : ZMod 2, g x = g 0 + g 1 := fun g ↦ by
      rw [Fintype.sum_eq_add 0 1 zero_ne_one]
      intro x ⟨hx0, hx1⟩
      exact absurd ((zmod2_cases x).resolve_left hx0) hx1
    simp_rw [h2, zero_smul, one_smul, zero_add, add_zero, d.phiSign_zero]
    rw [d.phiSign_add (e i) (f i), h.omega_ef i i, ite_eq_left_iff.mpr (fun hne ↦ absurd rfl hne)]
    simp only [ZMod.val_one, pow_one, neg_mul, one_mul, d.phiSign_eq_neg_one_pow]
    linarith [neg_one_pow_zmod2_pair (d.phiZeroOne (e i)) (d.phiZeroOne (f i))]
  simp_rw [hterm]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_pow_eq_pow_sum]

/-- Every `GenPurityData n` admits an adapted symplectic basis `(e, f)` with `e_i ∈ tA`,
`f_i ∈ tB` for `i < n - 1`, and `e_{n-1} = a`, `f_{n-1} = b`. -/
theorem GenPurityData.exists_sympBasis {n : ℕ} (d : GenPurityData n) :
    ∃ e f : Fin n → SympVec n, IsSympBasis e f ∧
      (∀ i : Fin n, i.val < n - 1 → e i ∈ d.tA) ∧
      e ⟨n - 1, by have := d.hn; omega⟩ = d.a ∧
      (∀ i : Fin n, i.val < n - 1 → f i ∈ d.tB) ∧
      f ⟨n - 1, by have := d.hn; omega⟩ = d.b := by
  let bA : Module.Basis (Fin (n - 1)) (ZMod 2) d.tA :=
    Module.finBasisOfFinrankEq (ZMod 2) d.tA d.htA_dim
  let lastIdx : Fin n := ⟨n - 1, by have := d.hn; omega⟩
  let e : Fin n → SympVec n := fun i ↦
    if h : i.val < n - 1 then (bA ⟨i.val, h⟩ : SympVec n) else d.a
  have he_lt : ∀ i : Fin n, i.val < n - 1 → e i ∈ d.tA := fun i hi ↦ by
    dsimp only [e]; split_ifs; exact (bA ⟨i.val, hi⟩).2
  have he_last : e lastIdx = d.a := by simp [e, lastIdx]
  have he_memA : ∀ i : Fin n, e i ∈ d.A := fun i ↦ by
    dsimp only [e]
    split_ifs with h
    · exact d.htA_le (bA ⟨i.val, h⟩).2
    · exact d.ha_mem
  have he_span : Submodule.span (ZMod 2) (Set.range e) = d.A := by
    rw [← d.span_tA_a]
    refine le_antisymm (Submodule.span_le.mpr ?_) (sup_le ?_ ?_)
    · rintro _ ⟨i, rfl⟩; by_cases hi : i.val < n - 1
      · exact Submodule.mem_sup_left (he_lt i hi)
      · exact Submodule.mem_sup_right (Submodule.subset_span (by simp [e, hi]))
    · intro x hx
      have hval : x = ∑ k : Fin (n - 1), bA.repr ⟨x, hx⟩ k • (bA k : SympVec n) := by
        simpa only [Submodule.coe_sum, SetLike.val_smul] using
          congrArg Subtype.val (bA.sum_repr ⟨x, hx⟩).symm
      rw [hval]
      exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _
        (Submodule.subset_span ⟨⟨k.val, by have := d.hn; omega⟩, by simp [e, k.isLt]⟩)
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
        (Submodule.subset_span ⟨lastIdx, he_last⟩))
  let Ψ : d.B →ₗ[ZMod 2] (Fin n → ZMod 2) :=
    { toFun := fun y i ↦ sympOmega (e i) y.1
      map_add' := fun y₁ y₂ ↦ funext fun i ↦ sympOmega_add_right (e i) y₁.1 y₂.1
      map_smul' := fun c y ↦ funext fun i ↦ by simp }
  have hΨ_inj : Function.Injective Ψ := by
    rw [injective_iff_map_eq_zero]; intro y hy
    have hA_orth : ∀ x ∈ d.A, sympOmega x y.1 = 0 := by
      rw [← he_span]; intro x hx; induction hx using Submodule.span_induction with
      | mem z hz => rcases hz with ⟨i, rfl⟩; exact congrFun hy i
      | zero => exact sympOmega_zero_left y.1
      | add u v _ _ hu hv => rw [sympOmega_add_left, hu, hv, add_zero]
      | smul c u _ hu => rw [sympOmega_smul_left, hu, mul_zero]
    refine Subtype.ext (sympOmega_nondegenerate fun v ↦ ?_)
    rw [sympOmega_comm]
    rcases Submodule.mem_sup.mp (by rw [d.sup_eq_top]; trivial : v ∈ d.A ⊔ d.B) with
      ⟨x, hxA, z, hzB, rfl⟩
    rw [sympOmega_add_left, hA_orth x hxA, d.hB.abelian hzB y.2, add_zero]
  have hΨ_bij : Function.Bijective Ψ := by
    have hfin : Module.finrank (ZMod 2) d.B = Module.finrank (ZMod 2) (Fin n → ZMod 2) := by
      rw [d.hB.finrank, Module.finrank_pi, Fintype.card_fin]
    exact ⟨hΨ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hΨ_inj⟩
  let Ψe : d.B ≃ₗ[ZMod 2] (Fin n → ZMod 2) := LinearEquiv.ofBijective Ψ hΨ_bij
  let f : Fin n → SympVec n := fun j ↦ (Ψe.symm (Pi.single j 1) : SympVec n)
  have hf_memB : ∀ j : Fin n, f j ∈ d.B := fun j ↦ (Ψe.symm (Pi.single j 1)).2
  have hω_ef : ∀ i j : Fin n, sympOmega (e i) (f j) = if i = j then 1 else 0 := fun i j ↦ by
    let v : Fin n → ZMod 2 := Pi.single j 1
    have h1 := congrFun (Ψe.apply_symm_apply v) i
    change sympOmega (e i) (f j) = v i at h1
    rw [h1]; exact Pi.single_apply j (1 : ZMod 2) i
  have hf_lt : ∀ j : Fin n, j.val < n - 1 → f j ∈ d.tB := fun j hj ↦ by
    rcases Submodule.mem_sup.mp (d.span_tB_b ▸ hf_memB j) with ⟨tb, htb, u, hu, hadd⟩
    rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
    have hω0 : sympOmega d.a (f j) = 0 := by
      rw [← he_last, hω_ef]; exact ite_eq_right_iff.mpr fun hne ↦ by
        have := congrArg Fin.val hne; dsimp [lastIdx] at this; omega
    have hc : c = 0 := by
      rw [← hadd, sympOmega_add_right, d.ha_comm tb htb, zero_add, sympOmega_smul_right,
        d.omega_a_b, mul_one] at hω0; exact hω0
    rw [← hadd, hc, zero_smul, add_zero]; exact htb
  have hf_last : f lastIdx = d.b := by
    let v : Fin n → ZMod 2 := Pi.single lastIdx 1
    have hΨb : Ψe ⟨d.b, d.hb_mem⟩ = v := by
      ext i; change sympOmega (e i) d.b = v i
      rw [show v i = if i = lastIdx then 1 else 0 from Pi.single_apply lastIdx (1 : ZMod 2) i]
      by_cases hi : i = lastIdx
      · subst hi; simp [he_last, d.omega_a_b]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi]
        exact d.hb_comm (e i) (he_lt i (by have : i.val ≠ n - 1 := fun h ↦ hi (Fin.ext h); omega))
    exact congrArg Subtype.val (Ψe.symm_apply_eq.mpr hΨb.symm)
  exact ⟨e, f, ⟨fun i j ↦ d.hA.abelian (he_memA i) (he_memA j),
    fun i j ↦ d.hB.abelian (hf_memB i) (hf_memB j), hω_ef⟩, he_lt, he_last, hf_lt, hf_last⟩

/-- Exact evaluation of the Gauss sum $\Delta(\phi) = -2^n$. -/
theorem GenPurityData.gaussSum_eq {n : ℕ} (d : GenPurityData n) : d.gaussSum = -(2 ^ n : ℤ) := by
  obtain ⟨e, f, hbasis, he_lt, he_last, _, hf_last⟩ := d.exists_sympBasis
  rw [d.gaussSum_eq_of_isSympBasis hbasis]
  let lastIdx : Fin n := ⟨n - 1, by have := d.hn; omega⟩
  have hsum : (∑ i : Fin n, (d.phiZeroOne (e i) * d.phiZeroOne (f i)).val) = 1 := by
    rw [Finset.sum_eq_single lastIdx]
    · rw [he_last, hf_last, (d.phiZeroOne_eq_one_iff d.a).mpr d.a_mem_setL,
        (d.phiZeroOne_eq_one_iff d.b).mpr d.b_mem_setL, mul_one]; rfl
    · intro i _ hi
      have hlt : i.val < n - 1 := by have : i.val ≠ n - 1 := fun h ↦ hi (Fin.ext h); omega
      have he0 : d.phiZeroOne (e i) = 0 := by
        have hdec : ((0 : ZMod 2) • d.a + e i) + ((0 : ZMod 2) • d.b + 0) = e i := by simp
        rw [← hdec, d.phiZeroOne_decomp (he_lt i hlt) d.tB.zero_mem]; simp
      simp [he0]
    · intro h; exact (h (Finset.mem_univ lastIdx)).elim
  rw [hsum, pow_one, mul_neg_one]

/-- Arf invariant sum $\sum_{i=1}^n \varphi(e_i)\varphi(f_i) \in \mathbb{Z}_2$ of a symplectic
basis `(e, f)`. -/
noncomputable def GenPurityData.arfSum {n : ℕ} (d : GenPurityData n) (e f : Fin n → SympVec n) :
    ZMod 2 :=
  ∑ i : Fin n, d.phiZeroOne (e i) * d.phiZeroOne (f i)

theorem GenPurityData.arfSum_def {n : ℕ} (d : GenPurityData n) (e f : Fin n → SympVec n) :
    d.arfSum e f = ∑ i : Fin n, d.phiZeroOne (e i) * d.phiZeroOne (f i) := by rfl

/-- Invariance of the Arf sum under SWAP gates permuting two sites. -/
theorem GenPurityData.arfSum_swap {n : ℕ} (d : GenPurityData n) (e f : Fin n → SympVec n)
    (i j : Fin n) :
    d.arfSum (e ∘ Equiv.swap i j) (f ∘ Equiv.swap i j) = d.arfSum e f := by
  simp only [arfSum_def, Function.comp_apply]
  exact Equiv.sum_comp (Equiv.swap i j) fun k ↦ d.phiZeroOne (e k) * d.phiZeroOne (f k)

/-- Invariance of the Arf sum under a Hadamard gate exchanging `e i ↔ f i`. -/
theorem GenPurityData.arfSum_hadamard {n : ℕ} (d : GenPurityData n) (e f : Fin n → SympVec n)
    (i : Fin n) :
    d.arfSum (Function.update e i (f i)) (Function.update f i (e i)) = d.arfSum e f := by
  simp only [arfSum_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : k = i
  · subst hk; simp [mul_comm]
  · simp [hk]

/-- Local phase-gate invariance $\varphi(e_i + f_i)\varphi(f_i) = \varphi(e_i)\varphi(f_i)$. -/
theorem GenPurityData.phiZeroOne_phase_local {n : ℕ} (d : GenPurityData n)
    {e f : Fin n → SympVec n} (h : IsSympBasis e f) (i : Fin n) :
    d.phiZeroOne (e i + f i) * d.phiZeroOne (f i) = d.phiZeroOne (e i) * d.phiZeroOne (f i) := by
  rw [d.phiZeroOne_add, h.omega_ef i i, ite_eq_left_iff.mpr (fun hne ↦ absurd rfl hne)]
  rcases zmod2_cases (d.phiZeroOne (e i)) with h1 | h1 <;>
    rcases zmod2_cases (d.phiZeroOne (f i)) with h2 | h2 <;> rw [h1, h2] <;> decide

/-- Invariance of the Arf sum under a phase gate $S_i : e_i \mapsto e_i + f_i$. -/
theorem GenPurityData.arfSum_phase {n : ℕ} (d : GenPurityData n)
    {e f : Fin n → SympVec n} (h : IsSympBasis e f) (i : Fin n) :
    d.arfSum (Function.update e i (e i + f i)) f = d.arfSum e f := by
  simp only [arfSum_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : k = i
  · subst hk; simp [d.phiZeroOne_phase_local h]
  · simp [hk]

/-- Local CNOT-gate invariance in $\mathbb{Z}_2$ for distinct sites `i ≠ j`. -/
theorem GenPurityData.phiZeroOne_cnot_local {n : ℕ} (d : GenPurityData n)
    {e f : Fin n → SympVec n} (h : IsSympBasis e f) {i j : Fin n} :
    d.phiZeroOne (e i + e j) * d.phiZeroOne (f i) +
      d.phiZeroOne (e j) * d.phiZeroOne (f i + f j) =
    d.phiZeroOne (e i) * d.phiZeroOne (f i) + d.phiZeroOne (e j) * d.phiZeroOne (f j) := by
  rw [d.phiZeroOne_add (e i) (e j), d.phiZeroOne_add (f i) (f j),
    h.omega_ee i j, h.omega_ff i j, add_zero, add_zero]
  set x := d.phiZeroOne (e i); set y := d.phiZeroOne (e j)
  set z := d.phiZeroOne (f i); set w := d.phiZeroOne (f j)
  calc (x + y) * z + y * (z + w) = x * z + (y * z + y * z) + y * w := by ring
    _ = x * z + y * w := by rw [zmod2_add_self, add_zero]

/-- Invariance of the Arf sum under a CNOT gate $\Lambda\mathrm{X}_{ij}$ (`i ≠ j`). -/
theorem GenPurityData.arfSum_cnot {n : ℕ} (d : GenPurityData n)
    {e f : Fin n → SympVec n} (h : IsSympBasis e f) {i j : Fin n} (hij : i ≠ j) :
    d.arfSum (Function.update e i (e i + e j)) (Function.update f j (f i + f j)) =
      d.arfSum e f := by
  simp only [arfSum_def]
  have hpair : ∀ g : Fin n → ZMod 2,
      ∑ k : Fin n, g k = g i + g j + ∑ k ∈ (Finset.univ.erase j).erase i, g k := fun g ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)]; ring
  rw [hpair, hpair]
  have hrest : ∑ k ∈ (Finset.univ.erase j).erase i,
      d.phiZeroOne (Function.update e i (e i + e j) k) *
        d.phiZeroOne (Function.update f j (f i + f j) k) =
      ∑ k ∈ (Finset.univ.erase j).erase i, d.phiZeroOne (e k) * d.phiZeroOne (f k) :=
    Finset.sum_congr rfl fun k hk ↦ by
      simp [(Finset.mem_erase.mp hk).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1]
  rw [hrest, Function.update_self, Function.update_of_ne hij, Function.update_of_ne hij.symm,
    Function.update_self, d.phiZeroOne_cnot_local h]

/-! ### 3. Symplectic extension of maximal Abelian subgroups and non-existence inside $J$ -/

/-- Any Abelian (isotropic) subspace `B` of `SympVec n` has dimension at most `n`. -/
theorem IsAbelianSubgroup.finrank_le {n : ℕ} {B : Submodule (ZMod 2) (SympVec n)}
    (hB : IsAbelianSubgroup B) : Module.finrank (ZMod 2) B ≤ n := by
  set k := Module.finrank (ZMod 2) B
  let bB : Module.Basis (Fin k) (ZMod 2) B := Module.finBasis (ZMod 2) B
  let Ψ : SympVec n →ₗ[ZMod 2] (Fin k → ZMod 2) :=
    { toFun := fun v i ↦ sympOmega (bB i : SympVec n) v
      map_add' := fun v₁ v₂ ↦ funext fun i ↦ sympOmega_add_right _ v₁ v₂
      map_smul' := fun c v ↦ funext fun i ↦ by simp }
  have hsurj : Function.Surjective Ψ := fun y ↦ by
    obtain ⟨ℓ, hℓ⟩ := (bB.constr (ZMod 2) y).exists_extend
    obtain ⟨v, hv⟩ := exists_sympOmega_repr ℓ
    refine ⟨v, funext fun i ↦ ?_⟩
    change sympOmega (bB i : SympVec n) v = y i
    rw [hv (bB i : SympVec n)]; simpa using LinearMap.congr_fun hℓ (bB i)
  have hle_ker : B ≤ LinearMap.ker Ψ := fun u hu ↦ funext fun i ↦ hB.apply (bB i).2 hu
  have hrank := LinearMap.finrank_range_add_finrank_ker Ψ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_pi, Fintype.card_fin,
    finrank_sympVec n] at hrank
  have hker_ge : k ≤ Module.finrank (ZMod 2) (LinearMap.ker Ψ) := Submodule.finrank_mono hle_ker
  omega

/-- Every maximal Abelian subspace `B` admits a basis `R` extending to a symplectic basis
`(R, R')` via $R'_j = w_j + \sum_{k < j} \omega(w_j, w_k) R_k$. -/
theorem exists_sympBasis_of_isMaxAbelian {n : ℕ} {B : Submodule (ZMod 2) (SympVec n)}
    (hB : IsMaxAbelian B) :
    ∃ R R' : Fin n → SympVec n,
      (∀ i, R i ∈ B) ∧ Submodule.span (ZMod 2) (Set.range R) = B ∧ IsSympBasis R R' := by
  let bB : Module.Basis (Fin n) (ZMod 2) B := Module.finBasisOfFinrankEq (ZMod 2) B hB.finrank
  let R : Fin n → SympVec n := fun i ↦ (bB i : SympVec n)
  have hR_mem : ∀ i, R i ∈ B := fun i ↦ (bB i).2
  have hR_span : Submodule.span (ZMod 2) (Set.range R) = B := by
    refine le_antisymm (Submodule.span_le.mpr ?_) fun x hx ↦ ?_
    · rintro _ ⟨i, rfl⟩; exact hR_mem i
    · have hx' : x = ∑ i : Fin n, bB.repr ⟨x, hx⟩ i • R i := by
        simpa only [Submodule.coe_sum, SetLike.val_smul] using
          congrArg Subtype.val (bB.sum_repr ⟨x, hx⟩).symm
      rw [hx']; exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  have hw_ex : ∀ j : Fin n, ∃ w : SympVec n, ∀ i : Fin n,
      sympOmega (R i) w = if i = j then 1 else 0 := fun j ↦ by
    obtain ⟨ℓ, hℓ⟩ := (bB.coord j).exists_extend
    obtain ⟨w, hw⟩ := exists_sympOmega_repr ℓ
    refine ⟨w, fun i ↦ ?_⟩
    rw [hw (R i)]
    have hcomp := LinearMap.congr_fun hℓ (bB i)
    simp only [LinearMap.comp_apply, Submodule.coe_subtype] at hcomp
    rw [hcomp, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, eq_comm]
  choose w hw using hw_ex
  let R' : Fin n → SympVec n := fun j ↦
    w j + ∑ k : Fin n, if k < j then sympOmega (w j) (w k) • R k else 0
  have hω_RR : ∀ i j, sympOmega (R i) (R j) = 0 := fun i j ↦ hB.abelian (hR_mem i) (hR_mem j)
  have hω_RR' : ∀ i j, sympOmega (R i) (R' j) = if i = j then 1 else 0 := fun i j ↦ by
    simp only [R', sympOmega_add_right, sympOmega_sum_right, hw j i]
    have hz : (∑ k : Fin n, sympOmega (R i) (if k < j then sympOmega (w j) (w k) • R k else 0)) =
        0 := Finset.sum_eq_zero fun k _ ↦ by split_ifs <;> simp [hω_RR]
    rw [hz, add_zero]
  have hω_R'R'_lt : ∀ {i j : Fin n}, i < j → sympOmega (R' i) (R' j) = 0 := fun {i j} hij ↦ by
    have h1 : (∑ k : Fin n, sympOmega (w i) (if k < j then sympOmega (w j) (w k) • R k else 0)) =
        sympOmega (w i) (w j) := by
      rw [Finset.sum_eq_single i]
      · simp [hij, sympOmega_comm (w i) (R i), hw i i, sympOmega_comm (w j) (w i)]
      · intro k _ hki
        split_ifs <;> [simp [sympOmega_comm (w i) (R k), hw i k, hki]; exact sympOmega_zero_right _]
      · intro h; exact (h (Finset.mem_univ i)).elim
    have h2 : (∑ m : Fin n, sympOmega (if m < i then sympOmega (w i) (w m) • R m else 0) (w j)) =
        0 := Finset.sum_eq_zero fun m _ ↦ by
      split_ifs with hm
      · simp [hw j m, ne_of_lt (lt_trans hm hij)]
      · exact sympOmega_zero_left _
    have h3 : (∑ m : Fin n, ∑ k : Fin n,
        sympOmega (if m < i then sympOmega (w i) (w m) • R m else 0)
          (if k < j then sympOmega (w j) (w k) • R k else 0)) = 0 :=
      Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun k _ ↦ by split_ifs <;> simp [hω_RR]
    dsimp only [R']
    rw [sympOmega_add_left, sympOmega_add_right, sympOmega_add_right, sympOmega_sum_right,
      sympOmega_sum_left, sympOmega_sum_left]; simp_rw [sympOmega_sum_right]
    rw [h1, h2, h3, add_zero, add_zero, zmod2_add_self]
  have hω_R'R' : ∀ i j, sympOmega (R' i) (R' j) = 0 := fun i j ↦ by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact hω_R'R'_lt hlt
    · exact sympOmega_self _
    · rw [sympOmega_comm]; exact hω_R'R'_lt hgt
  exact ⟨R, R', hR_mem, hR_span, hω_RR, hω_R'R', hω_RR'⟩

/-- The purity-invariant set $J$ contains no maximal Abelian subgroup. -/
theorem GenPurityData.no_maxAbelian_subset {n : ℕ} (d : GenPurityData n) :
    ¬ ∃ B : Submodule (ZMod 2) (SympVec n), IsMaxAbelian B ∧ (B : Set (SympVec n)) ⊆ d.setJ := by
  rintro ⟨B, hB, hsub⟩
  obtain ⟨R, R', hR_mem, _, hbasis⟩ := exists_sympBasis_of_isMaxAbelian hB
  have hsum0 : (∑ i : Fin n, (d.phiZeroOne (R i) * d.phiZeroOne (R' i)).val) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by simp [(d.phiZeroOne_eq_zero_iff (R i)).mpr (hsub (hR_mem i))]
  have hpos : d.gaussSum = (2 ^ n : ℤ) := by
    rw [d.gaussSum_eq_of_isSympBasis hbasis, hsum0, pow_zero, mul_one]
  have h2pos : (0 : ℤ) < (2 ^ n : ℤ) := by positivity
  linarith [d.gaussSum_eq]

/-- Any Abelian subgroup contained in $J$ has $\mathbb{Z}_2$-dimension at most $n - 1$. -/
theorem GenPurityData.finrank_le_sub_one_of_isAbelianSubgroup {n : ℕ} (d : GenPurityData n)
    {B : Submodule (ZMod 2) (SympVec n)} (hB : IsAbelianSubgroup B)
    (hsub : (B : Set (SympVec n)) ⊆ d.setJ) :
    Module.finrank (ZMod 2) B ≤ n - 1 := by
  have hle : Module.finrank (ZMod 2) B ≤ n := hB.finrank_le
  have hne : Module.finrank (ZMod 2) B ≠ n := fun heq ↦
    d.no_maxAbelian_subset ⟨B, (isMaxAbelian_iff B).mpr ⟨hB, heq⟩, hsub⟩
  have := d.hn; omega

/-- Sharpness of the $(n - 1)$ dimension bound: `d.tA` is an Abelian subgroup of dimension `n - 1`
contained in `d.setJ`. -/
theorem GenPurityData.tA_subset_setJ {n : ℕ} (d : GenPurityData n) :
    IsAbelianSubgroup d.tA ∧ (d.tA : Set (SympVec n)) ⊆ d.setJ := by
  refine ⟨(isAbelianSubgroup_iff _).mpr fun u hu v hv ↦
    d.hA.abelian (d.htA_le hu) (d.htA_le hv), fun u hu ↦ ?_⟩
  rw [← d.phiZeroOne_eq_zero_iff]
  have hdec : ((0 : ZMod 2) • d.a + u) + ((0 : ZMod 2) • d.b + 0) = u := by simp
  rw [← hdec, d.phiZeroOne_decomp hu d.tB.zero_mem]
  simp

/-- For any Abelian subgroup `M`, the intersection `M ∩ J` forms a `ZMod 2`-submodule of
`SympVec n` because `phiZeroOne` restricts to a linear form on `M`. -/
noncomputable def GenPurityData.interAbelian {n : ℕ} (d : GenPurityData n)
    (M : Submodule (ZMod 2) (SympVec n)) (hM : IsAbelianSubgroup M) :
    Submodule (ZMod 2) (SympVec n) where
  carrier := {u | u ∈ M ∧ u ∈ d.setJ}
  zero_mem' := ⟨M.zero_mem, d.zero_mem_setJ⟩
  add_mem' {u v} hu hv := ⟨M.add_mem hu.1 hv.1, by
    rw [← d.phiZeroOne_eq_zero_iff, d.phiZeroOne_add, (d.phiZeroOne_eq_zero_iff u).mpr hu.2,
      (d.phiZeroOne_eq_zero_iff v).mpr hv.2, hM.apply hu.1 hv.1]
    simp⟩
  smul_mem' c {u} hu := by
    rcases zmod2_cases c with rfl | rfl
    · simp [M.zero_mem, d.zero_mem_setJ]
    · simpa using hu

/-- Every maximal Abelian subgroup `M` intersects `d.setJ` in an Abelian subgroup of exact
`ZMod 2`-dimension `n - 1`. -/
theorem GenPurityData.finrank_inter_maxAbelian {n : ℕ} (d : GenPurityData n)
    (M : Submodule (ZMod 2) (SympVec n)) (hM : IsMaxAbelian M) :
    Module.finrank (ZMod 2) (d.interAbelian M ((isMaxAbelian_iff M).mp hM).1) = n - 1 := by
  let f : M →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun u ↦ d.phiZeroOne u.1
      map_add' := fun u v ↦ by
        simp [d.phiZeroOne_add, hM.abelian u.2 v.2]
      map_smul' := fun c u ↦ by
        rcases zmod2_cases c with rfl | rfl
        · simp [(d.phiZeroOne_eq_zero_iff 0).mpr d.zero_mem_setJ]
        · simp }
  have hsurj : Function.Surjective f := by
    have hnot : ¬ (M : Set (SympVec n)) ⊆ d.setJ := fun hsub ↦
      d.no_maxAbelian_subset ⟨M, hM, hsub⟩
    rw [Set.not_subset] at hnot
    rcases hnot with ⟨u₀, hu₀M, hu₀J⟩
    have hu₀1 : f ⟨u₀, hu₀M⟩ = 1 :=
      (d.phiZeroOne_eq_one_iff u₀).mpr ((d.mem_setL_iff u₀).mpr hu₀J)
    intro c
    refine ⟨c • ⟨u₀, hu₀M⟩, ?_⟩
    rw [map_smul, hu₀1, smul_eq_mul, mul_one]
  have hrank := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self, hM.finrank] at hrank
  let e : LinearMap.ker f ≃ₗ[ZMod 2] d.interAbelian M ((isMaxAbelian_iff M).mp hM).1 :=
    { toFun := fun u ↦ ⟨u.1.1, u.1.2, (d.phiZeroOne_eq_zero_iff u.1.1).mp u.2⟩
      invFun := fun u ↦ ⟨⟨u.1, u.2.1⟩, (d.phiZeroOne_eq_zero_iff u.1).mpr u.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rw [← e.finrank_eq]
  have := d.hn; omega

/-! ### 4. Constant commutant cardinalities for $J$ and $L$ -/

/-- Signed commutant sum $\Delta(P) = \sum_{Q \in C(P)} \phi(Q)$. -/
noncomputable def GenPurityData.commutantDiff {n : ℕ} (d : GenPurityData n) (P : SympVec n) : ℤ :=
  ∑ Q ∈ pauliCommutant P, d.phiSign Q

theorem GenPurityData.commutantDiff_def {n : ℕ} (d : GenPurityData n) (P : SympVec n) :
    d.commutantDiff P = ∑ Q ∈ pauliCommutant P, d.phiSign Q := by rfl

private lemma subsetCommutant_eq_inter {n : ℕ} (S : Finset (SympVec n)) (P : SympVec n) :
    subsetCommutant S P = S ∩ pauliCommutant P := by ext Q; simp

theorem GenPurityData.commutantDiff_eq_card_inter_sub {n : ℕ} (d : GenPurityData n)
    (P : SympVec n) :
    d.commutantDiff P =
      ((d.finsetJ ∩ pauliCommutant P).card : ℤ) - ((d.finsetL ∩ pauliCommutant P).card : ℤ) := by
  classical
  rw [d.commutantDiff_def, ← Finset.sum_filter_add_sum_filter_not (pauliCommutant P) (· ∈ d.setJ)]
  have hJ : (pauliCommutant P).filter (· ∈ d.setJ) = d.finsetJ ∩ pauliCommutant P := by
    ext Q; simp [and_comm]
  have hL : (pauliCommutant P).filter (fun Q ↦ Q ∉ d.setJ) = d.finsetL ∩ pauliCommutant P := by
    ext Q; simp [and_comm]
  have h1 : ∑ Q ∈ (pauliCommutant P).filter (· ∈ d.setJ), d.phiSign Q =
      (((pauliCommutant P).filter (· ∈ d.setJ)).card : ℤ) := by
    rw [Finset.sum_congr rfl fun Q hQ ↦ (d.phiSign_eq_one_iff Q).mpr (Finset.mem_filter.mp hQ).2]
    simp
  have h2 : ∑ Q ∈ (pauliCommutant P).filter (fun Q ↦ Q ∉ d.setJ), d.phiSign Q =
      -(((pauliCommutant P).filter (fun Q ↦ Q ∉ d.setJ)).card : ℤ) := by
    rw [Finset.sum_congr rfl fun Q hQ ↦
      (d.phiSign_eq_neg_one_iff Q).mpr ((d.mem_setL_iff Q).mpr (Finset.mem_filter.mp hQ).2)]
    simp
  rw [h1, h2, hJ, hL, sub_eq_add_neg]

theorem GenPurityData.commutantDiff_eq_card_sub {n : ℕ} (d : GenPurityData n) (P : SympVec n) :
    d.commutantDiff P =
      ((subsetCommutant d.finsetJ P).card : ℤ) - ((subsetCommutant d.finsetL P).card : ℤ) := by
  rw [d.commutantDiff_eq_card_inter_sub, subsetCommutant_eq_inter, subsetCommutant_eq_inter]

private lemma gaussSum_eq_phiSign_mul_commutantDiff {n : ℕ} (d : GenPurityData n) (P : SympVec n) :
    d.gaussSum = d.phiSign P * (2 * d.commutantDiff P - d.gaussSum) := by
  classical
  have h1 : d.gaussSum = ∑ Q : SympVec n, d.phiSign (P + Q) := by
    rw [d.gaussSum_def]; exact (Equiv.sum_comp (Equiv.addLeft P) d.phiSign).symm
  have hterm : ∀ Q : SympVec n, (-1 : ℤ) ^ (sympOmega P Q).val * d.phiSign Q =
      (if sympOmega P Q = 0 then 2 * d.phiSign Q else 0) - d.phiSign Q := fun Q ↦ by
    rcases zmod2_cases (sympOmega P Q) with h | h <;> rw [h]
    · simp; ring
    · change (-1 : ℤ) ^ 1 * d.phiSign Q = 0 - d.phiSign Q; ring
  have hfilt : Finset.univ.filter (fun Q ↦ sympOmega P Q = 0) = pauliCommutant P := by
    ext Q; simp
  have hsum : (∑ Q : SympVec n, (-1 : ℤ) ^ (sympOmega P Q).val * d.phiSign Q) =
      2 * d.commutantDiff P - d.gaussSum := by
    simp_rw [hterm, Finset.sum_sub_distrib, ← d.gaussSum_def, ← Finset.sum_filter,
      ← Finset.mul_sum, hfilt, ← d.commutantDiff_def]
  conv_lhs => rw [h1]
  rw [← hsum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun Q _ ↦ by rw [d.phiSign_add]; ring

/-- For every $P \in J$, the signed commutant sum equals $\Delta(P) = -2^n$. -/
theorem GenPurityData.commutantDiff_of_mem_setJ {n : ℕ} (d : GenPurityData n)
    {P : SympVec n} (hP : P ∈ d.setJ) : d.commutantDiff P = -(2 ^ n : ℤ) := by
  have h := gaussSum_eq_phiSign_mul_commutantDiff d P
  rw [(d.phiSign_eq_one_iff P).mpr hP, one_mul, d.gaussSum_eq] at h; linarith

/-- For every $P \in L$, the signed commutant sum vanishes: $\Delta(P) = 0$. -/
theorem GenPurityData.commutantDiff_of_mem_setL {n : ℕ} (d : GenPurityData n)
    {P : SympVec n} (hP : P ∈ d.setL) : d.commutantDiff P = 0 := by
  have h := gaussSum_eq_phiSign_mul_commutantDiff d P
  rw [(d.phiSign_eq_neg_one_iff P).mpr hP] at h; linarith

private lemma card_subsetCommutant_add {n : ℕ} (d : GenPurityData n) (P : SympVec n) :
    (subsetCommutant d.finsetJ P).card + (subsetCommutant d.finsetL P).card =
      (pauliCommutant P).card := by
  have hdisj : Disjoint (subsetCommutant d.finsetJ P) (subsetCommutant d.finsetL P) := by
    rw [Finset.disjoint_left]; intro Q h1 h2; simp_all
  have hunion : subsetCommutant d.finsetJ P ∪ subsetCommutant d.finsetL P = pauliCommutant P := by
    ext Q; simp only [Finset.mem_union, mem_subsetCommutant_iff, d.mem_finsetJ_iff,
      d.mem_finsetL_iff, mem_pauliCommutant_iff]; tauto
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

private lemma card_finsetJ_add_finsetL {n : ℕ} (d : GenPurityData n) :
    d.finsetJ.card + d.finsetL.card = 4 ^ n := by
  have hadd := card_subsetCommutant_add d 0
  have hJ0 : subsetCommutant d.finsetJ 0 = d.finsetJ := by ext Q; simp
  have hL0 : subsetCommutant d.finsetL 0 = d.finsetL := by ext Q; simp
  have hP0 : pauliCommutant (0 : SympVec n) = Finset.univ := by ext Q; simp
  rwa [hJ0, hL0, hP0, Finset.card_univ, card_sympVec] at hadd

/-- Cardinality of the purity-invariant subset: $|J| = 2^{n-1}(2^n - 1)$. -/
theorem GenPurityData.card_finsetJ {n : ℕ} (d : GenPurityData n) :
    d.finsetJ.card = 2 ^ (n - 1) * (2 ^ n - 1) := by
  have hadd := card_finsetJ_add_finsetL d
  have hsub :=
    (d.commutantDiff_eq_card_sub 0).symm.trans (d.commutantDiff_of_mem_setJ d.zero_mem_setJ)
  have hJ0 : subsetCommutant d.finsetJ 0 = d.finsetJ := by ext Q; simp
  have hL0 : subsetCommutant d.finsetL 0 = d.finsetL := by ext Q; simp
  rw [hJ0, hL0] at hsub
  have h2n := pow_two_mul_sub n d.hn
  have h4n : 4 ^ n = 2 * (2 ^ (n - 1) * 2 ^ n) := by rw [four_pow_eq, h2n]; ring
  have hge1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
  zify [hge1]
  have haddZ : (d.finsetJ.card : ℤ) + (d.finsetL.card : ℤ) = (4 ^ n : ℤ) := by exact_mod_cast hadd
  have h2nZ : (2 ^ n : ℤ) = 2 * (2 ^ (n - 1) : ℤ) := by exact_mod_cast h2n
  have h4nZ : (4 ^ n : ℤ) = 2 * ((2 ^ (n - 1) : ℤ) * (2 ^ n : ℤ)) := by exact_mod_cast h4n
  linarith

/-- Cardinality of the complement: $|L| = 2^{n-1}(2^n + 1)$. -/
theorem GenPurityData.card_finsetL {n : ℕ} (d : GenPurityData n) :
    d.finsetL.card = 2 ^ (n - 1) * (2 ^ n + 1) := by
  have hadd := card_finsetJ_add_finsetL d; rw [d.card_finsetJ] at hadd
  have h4n : 4 ^ n = 2 * (2 ^ (n - 1) * 2 ^ n) := by rw [four_pow_eq, pow_two_mul_sub n d.hn]; ring
  have hge1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
  zify [hge1] at hadd ⊢
  have h4nZ : (4 ^ n : ℤ) = 2 * ((2 ^ (n - 1) : ℤ) * (2 ^ n : ℤ)) := by exact_mod_cast h4n
  linarith

/-- Commutant cardinality $|C_J(P)| = 2^{n-1}(2^{n-1} - 1)$ for $1 \ne P \in J$. -/
theorem GenPurityData.card_subsetCommutant_finsetJ_of_mem_setJ {n : ℕ} (d : GenPurityData n)
    {P : SympVec n} (hP : P ∈ d.setJ) (hP0 : P ≠ 0) :
    (subsetCommutant d.finsetJ P).card = 2 ^ (n - 1) * (2 ^ (n - 1) - 1) := by
  have hadd := card_subsetCommutant_add d P
  rw [card_pauliCommutant_ne_zero d.hn hP0] at hadd
  have hsub := (d.commutantDiff_eq_card_sub P).symm.trans (d.commutantDiff_of_mem_setJ hP)
  have hge1 : 1 ≤ 2 ^ (n - 1) := Nat.one_le_pow (n - 1) 2 (by decide)
  zify [hge1]
  have haddZ : ((subsetCommutant d.finsetJ P).card : ℤ) +
      ((subsetCommutant d.finsetL P).card : ℤ) = 2 * (4 ^ (n - 1) : ℤ) := by exact_mod_cast hadd
  have h2nZ : (2 ^ n : ℤ) = 2 * (2 ^ (n - 1) : ℤ) := by exact_mod_cast pow_two_mul_sub n d.hn
  have h4n1Z : (4 ^ (n - 1) : ℤ) = (2 ^ (n - 1) : ℤ) * (2 ^ (n - 1) : ℤ) := by
    exact_mod_cast four_pow_eq (n - 1)
  linarith

/-- Commutant cardinality $|C_L(P)| = 2^{n-1}(2^{n-1} + 1)$ for $1 \ne P \in J$. -/
theorem GenPurityData.card_subsetCommutant_finsetL_of_mem_setJ {n : ℕ} (d : GenPurityData n)
    {P : SympVec n} (hP : P ∈ d.setJ) (hP0 : P ≠ 0) :
    (subsetCommutant d.finsetL P).card = 2 ^ (n - 1) * (2 ^ (n - 1) + 1) := by
  have hadd := card_subsetCommutant_add d P
  rw [card_pauliCommutant_ne_zero d.hn hP0,
    d.card_subsetCommutant_finsetJ_of_mem_setJ hP hP0] at hadd
  have hge1 : 1 ≤ 2 ^ (n - 1) := Nat.one_le_pow (n - 1) 2 (by decide)
  zify [hge1] at hadd ⊢
  have h4n1Z : (4 ^ (n - 1) : ℤ) = (2 ^ (n - 1) : ℤ) * (2 ^ (n - 1) : ℤ) := by
    exact_mod_cast four_pow_eq (n - 1)
  linarith

/-- Commutant cardinality $|C_J(P)| = 4^{n-1}$ for $P \in L$. -/
theorem GenPurityData.card_subsetCommutant_finsetJ_of_mem_setL {n : ℕ} (d : GenPurityData n)
    {P : SympVec n} (hP : P ∈ d.setL) :
    (subsetCommutant d.finsetJ P).card = 4 ^ (n - 1) := by
  have hP0 : P ≠ 0 := fun h0 ↦ (d.mem_setL_iff P).mp hP (h0 ▸ d.zero_mem_setJ)
  have hadd := card_subsetCommutant_add d P; rw [card_pauliCommutant_ne_zero d.hn hP0] at hadd
  have hsub := (d.commutantDiff_eq_card_sub P).symm.trans (d.commutantDiff_of_mem_setL hP)
  have haddZ : ((subsetCommutant d.finsetJ P).card : ℤ) +
      ((subsetCommutant d.finsetL P).card : ℤ) = 2 * (4 ^ (n - 1) : ℤ) := by exact_mod_cast hadd
  exact_mod_cast (by linarith : ((subsetCommutant d.finsetJ P).card : ℤ) = (4 ^ (n - 1) : ℤ))

/-- Commutant cardinality $|C_L(P)| = 4^{n-1}$ for $P \in L$. -/
theorem GenPurityData.card_subsetCommutant_finsetL_of_mem_setL {n : ℕ} (d : GenPurityData n)
    {P : SympVec n} (hP : P ∈ d.setL) :
    (subsetCommutant d.finsetL P).card = 4 ^ (n - 1) := by
  have hP0 : P ≠ 0 := fun h0 ↦ (d.mem_setL_iff P).mp hP (h0 ▸ d.zero_mem_setJ)
  have hadd := card_subsetCommutant_add d P
  rw [card_pauliCommutant_ne_zero d.hn hP0, d.card_subsetCommutant_finsetJ_of_mem_setL hP] at hadd
  omega

/-- Qualitative independence of subset-commutant cardinalities across non-identity elements of $J$
and across elements of $L$. -/
theorem GenPurityData.commutant_card_independent {n : ℕ} (d : GenPurityData n) :
    (∀ P₁ ∈ d.setJ, P₁ ≠ 0 → ∀ P₂ ∈ d.setJ, P₂ ≠ 0 →
      (subsetCommutant d.finsetJ P₁).card = (subsetCommutant d.finsetJ P₂).card ∧
      (subsetCommutant d.finsetL P₁).card = (subsetCommutant d.finsetL P₂).card) ∧
    (∀ Q₁ ∈ d.setL, ∀ Q₂ ∈ d.setL,
      (subsetCommutant d.finsetJ Q₁).card = (subsetCommutant d.finsetJ Q₂).card ∧
      (subsetCommutant d.finsetL Q₁).card = (subsetCommutant d.finsetL Q₂).card) := by
  refine ⟨fun P₁ hP₁ hP₁0 P₂ hP₂ hP₂0 ↦ ⟨?_, ?_⟩, fun Q₁ hQ₁ Q₂ hQ₂ ↦ ⟨?_, ?_⟩⟩
  · rw [d.card_subsetCommutant_finsetJ_of_mem_setJ hP₁ hP₁0,
      d.card_subsetCommutant_finsetJ_of_mem_setJ hP₂ hP₂0]
  · rw [d.card_subsetCommutant_finsetL_of_mem_setJ hP₁ hP₁0,
      d.card_subsetCommutant_finsetL_of_mem_setJ hP₂ hP₂0]
  · rw [d.card_subsetCommutant_finsetJ_of_mem_setL hQ₁,
      d.card_subsetCommutant_finsetJ_of_mem_setL hQ₂]
  · rw [d.card_subsetCommutant_finsetL_of_mem_setL hQ₁,
      d.card_subsetCommutant_finsetL_of_mem_setL hQ₂]

/-! ### 5. Algebraic closure relations and Case 1 errata counterexamples -/

private lemma exists_anticomm_of_card_lt {n : ℕ} {S : Finset (SympVec n)} {w : SympVec n}
    (hlt : (subsetCommutant S w).card < S.card) : ∃ u ∈ S, sympOmega w u = 1 := by
  obtain ⟨u, huS, huNot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hω0 : sympOmega w u ≠ 0 := fun h0 ↦ huNot ((mem_subsetCommutant_iff S w u).mpr ⟨huS, h0⟩)
  exact ⟨u, huS, (zmod2_cases _).resolve_left hω0⟩

/-- Anti-commutator closure $\{J, J\} = J$ for all $n \ge 1$. -/
theorem GenPurityData.setAntiComm_setJ_setJ {n : ℕ} (d : GenPurityData n) :
    setAntiComm d.setJ d.setJ = d.setJ := by
  ext w; rw [mem_setAntiComm_iff]
  refine ⟨?_, fun hw ↦ ⟨0, d.zero_mem_setJ, w, hw, sympOmega_zero_left w, zero_add w⟩⟩
  rintro ⟨u, hu, v, hv, hω, rfl⟩
  rw [← d.phiZeroOne_eq_zero_iff, d.phiZeroOne_add, (d.phiZeroOne_eq_zero_iff u).mpr hu,
    (d.phiZeroOne_eq_zero_iff v).mpr hv, hω]; simp

/-- Anti-commutator closure $\{J, L\} = L$ for all $n \ge 1$. -/
theorem GenPurityData.setAntiComm_setJ_setL {n : ℕ} (d : GenPurityData n) :
    setAntiComm d.setJ d.setL = d.setL := by
  ext w; rw [mem_setAntiComm_iff]
  refine ⟨?_, fun hw ↦ ⟨0, d.zero_mem_setJ, w, hw, sympOmega_zero_left w, zero_add w⟩⟩
  rintro ⟨u, hu, v, hv, hω, rfl⟩
  rw [← d.phiZeroOne_eq_one_iff, d.phiZeroOne_add, (d.phiZeroOne_eq_zero_iff u).mpr hu,
    (d.phiZeroOne_eq_one_iff v).mpr hv, hω]; simp

/-- Anti-commutator closure $\{L, L\} = J$ for all $n \ge 1$. -/
theorem GenPurityData.setAntiComm_setL_setL {n : ℕ} (d : GenPurityData n) :
    setAntiComm d.setL d.setL = d.setJ := by
  ext w; rw [mem_setAntiComm_iff]; constructor
  · rintro ⟨u, hu, v, hv, hω, rfl⟩
    rw [← d.phiZeroOne_eq_zero_iff, d.phiZeroOne_add, (d.phiZeroOne_eq_one_iff u).mpr hu,
      (d.phiZeroOne_eq_one_iff v).mpr hv, hω, add_zero]; decide
  · intro hw
    by_cases hw0 : w = 0
    · subst hw0
      exact ⟨d.a, d.a_mem_setL, d.a, d.a_mem_setL, sympOmega_self d.a, sympVec_add_self d.a⟩
    · have hpos : 0 < (subsetCommutant d.finsetL w).card := by
        rw [d.card_subsetCommutant_finsetL_of_mem_setJ hw hw0]; positivity
      obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
      rw [mem_subsetCommutant_iff, d.mem_finsetL_iff, ← d.mem_setL_iff] at hu
      have hv : w + u ∈ d.setL := by
        rw [← d.phiZeroOne_eq_one_iff, d.phiZeroOne_add, (d.phiZeroOne_eq_zero_iff w).mpr hw,
          (d.phiZeroOne_eq_one_iff u).mpr hu.1, hu.2]; simp
      refine ⟨u, hu.1, w + u, hv, by rw [sympOmega_add_right, sympOmega_comm u w, hu.2,
        sympOmega_self, add_zero], by rw [add_comm w u, ← add_assoc, sympVec_add_self, zero_add]⟩

/-- Commutator closure $[L, L] = L$ for all $n \ge 1$. -/
theorem GenPurityData.setComm_setL_setL {n : ℕ} (d : GenPurityData n) :
    setComm d.setL d.setL = d.setL := by
  ext w; rw [mem_setComm_iff]; constructor
  · rintro ⟨u, hu, v, hv, hω, rfl⟩
    rw [← d.phiZeroOne_eq_one_iff, d.phiZeroOne_add, (d.phiZeroOne_eq_one_iff u).mpr hu,
      (d.phiZeroOne_eq_one_iff v).mpr hv, hω]; decide
  · intro hw
    have hlt : (subsetCommutant d.finsetL w).card < d.finsetL.card := by
      rw [d.card_subsetCommutant_finsetL_of_mem_setL hw, d.card_finsetL, four_pow_eq]
      have hpos : 0 < 2 ^ (n - 1) := by positivity
      have hle : 2 ^ (n - 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (Nat.sub_le n 1)
      exact Nat.mul_lt_mul_of_pos_left (by omega) hpos
    obtain ⟨u, huL, hω1⟩ := exists_anticomm_of_card_lt hlt
    have huL' : u ∈ d.setL := (d.mem_setL_iff u).mpr ((d.mem_finsetL_iff u).mp huL)
    have hvL : w + u ∈ d.setL := by
      rw [← d.phiZeroOne_eq_one_iff, d.phiZeroOne_add, (d.phiZeroOne_eq_one_iff w).mpr hw,
        (d.phiZeroOne_eq_one_iff u).mpr huL', hω1]; decide
    refine ⟨u, huL', w + u, hvL, by rw [sympOmega_add_right, sympOmega_comm u w, hω1,
      sympOmega_self, add_zero], by rw [add_comm w u, ← add_assoc, sympVec_add_self, zero_add]⟩

/-- Commutator closure $[J, J] = L$ for $n \ge 2$. -/
theorem GenPurityData.setComm_setJ_setJ {n : ℕ} (d : GenPurityData n) (hn2 : 2 ≤ n) :
    setComm d.setJ d.setJ = d.setL := by
  ext w; rw [mem_setComm_iff]; constructor
  · rintro ⟨u, hu, v, hv, hω, rfl⟩
    rw [← d.phiZeroOne_eq_one_iff, d.phiZeroOne_add, (d.phiZeroOne_eq_zero_iff u).mpr hu,
      (d.phiZeroOne_eq_zero_iff v).mpr hv, hω]; simp
  · intro hw
    have hlt : (subsetCommutant d.finsetJ w).card < d.finsetJ.card := by
      rw [d.card_subsetCommutant_finsetJ_of_mem_setL hw, d.card_finsetJ, four_pow_eq]
      have hpos : 0 < 2 ^ (n - 1) := by positivity
      have h2n := pow_two_mul_sub n d.hn
      have h2ge : 2 ≤ 2 ^ (n - 1) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      exact Nat.mul_lt_mul_of_pos_left (by omega) hpos
    obtain ⟨u, huJ, hω1⟩ := exists_anticomm_of_card_lt hlt
    have huJ' : u ∈ d.setJ := (d.mem_finsetJ_iff u).mp huJ
    have hvJ : w + u ∈ d.setJ := by
      rw [← d.phiZeroOne_eq_zero_iff, d.phiZeroOne_add, (d.phiZeroOne_eq_one_iff w).mpr hw,
        (d.phiZeroOne_eq_zero_iff u).mpr huJ', hω1]; decide
    refine ⟨u, huJ', w + u, hvJ, by rw [sympOmega_add_right, sympOmega_comm u w, hω1,
      sympOmega_self, add_zero], by rw [add_comm w u, ← add_assoc, sympVec_add_self, zero_add]⟩

/-- Sharp commutator closure $[J, L] = J^\circ$ for $n \ge 2$. -/
theorem GenPurityData.setComm_setJ_setL {n : ℕ} (d : GenPurityData n) (hn2 : 2 ≤ n) :
    setComm d.setJ d.setL = (d.finsetJCircle : Set (SympVec n)) := by
  ext w; rw [mem_setComm_iff, Finset.mem_coe, d.mem_finsetJCircle_iff]; constructor
  · rintro ⟨u, hu, v, hv, hω, rfl⟩
    refine ⟨?_, fun h0 ↦ ?_⟩
    · rw [← d.phiZeroOne_eq_zero_iff, d.phiZeroOne_add, (d.phiZeroOne_eq_zero_iff u).mpr hu,
        (d.phiZeroOne_eq_one_iff v).mpr hv, hω]; decide
    · rw [(sympVec_add_eq_zero_iff u v).mp h0, sympOmega_self] at hω; exact zero_ne_one hω
  · rintro ⟨hw, hw0⟩
    have hlt : (subsetCommutant d.finsetJ w).card < d.finsetJ.card := by
      rw [d.card_subsetCommutant_finsetJ_of_mem_setJ hw hw0, d.card_finsetJ]
      have hpos : 0 < 2 ^ (n - 1) := by positivity
      have hlt2 : 2 ^ (n - 1) < 2 ^ n := Nat.pow_lt_pow_right (by decide) (by omega)
      have hge1 : 1 ≤ 2 ^ (n - 1) := Nat.one_le_pow (n - 1) 2 (by decide)
      exact Nat.mul_lt_mul_of_pos_left (by omega) hpos
    obtain ⟨u, huJ, hω1⟩ := exists_anticomm_of_card_lt hlt
    have huJ' : u ∈ d.setJ := (d.mem_finsetJ_iff u).mp huJ
    have hvL : w + u ∈ d.setL := by
      rw [← d.phiZeroOne_eq_one_iff, d.phiZeroOne_add, (d.phiZeroOne_eq_zero_iff w).mpr hw,
        (d.phiZeroOne_eq_zero_iff u).mpr huJ', hω1]; simp
    refine ⟨u, huJ', w + u, hvL, by rw [sympOmega_add_right, sympOmega_comm u w, hω1,
      sympOmega_self, add_zero], by rw [add_comm w u, ← add_assoc, sympVec_add_self, zero_add]⟩

private lemma setJ_eq_singleton_zero_of_eq_one {n : ℕ} (d : GenPurityData n) (hn1 : n = 1) :
    d.setJ = {0} := by
  have hcard : d.finsetJ.card = 1 := by rw [d.card_finsetJ, hn1]; norm_num
  have h0 : (0 : SympVec n) ∈ d.finsetJ := (d.mem_finsetJ_iff 0).mpr d.zero_mem_setJ
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard
  have h0x : (0 : SympVec n) = x := Finset.mem_singleton.mp (hx ▸ h0)
  ext w; rw [← d.mem_finsetJ_iff, hx, Finset.mem_singleton, ← h0x, Set.mem_singleton_iff]

/-- Single-qubit vanishing $[J, J] = \emptyset$ for $n = 1$. -/
theorem GenPurityData.setComm_setJ_setJ_of_eq_one {n : ℕ} (d : GenPurityData n) (hn1 : n = 1) :
    setComm d.setJ d.setJ = ∅ := by
  ext w; simp only [mem_setComm_iff, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro u hu _ _ hω
  rw [setJ_eq_singleton_zero_of_eq_one d hn1, Set.mem_singleton_iff] at hu
  rw [hu, sympOmega_zero_left] at hω; exact (zero_ne_one hω).elim

/-- Single-qubit vanishing $[J, L] = \emptyset$ for $n = 1$. -/
theorem GenPurityData.setComm_setJ_setL_of_eq_one {n : ℕ} (d : GenPurityData n) (hn1 : n = 1) :
    setComm d.setJ d.setL = ∅ := by
  ext w; simp only [mem_setComm_iff, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro u hu _ _ hω
  rw [setJ_eq_singleton_zero_of_eq_one d hn1, Set.mem_singleton_iff] at hu
  rw [hu, sympOmega_zero_left] at hω; exact (zero_ne_one hω).elim

private lemma exists_mem_finsetJCircle {n : ℕ} (d : GenPurityData n) (hn2 : 2 ≤ n) :
    ∃ u : SympVec n, u ∈ d.finsetJCircle := by
  have hcard : 1 < d.finsetJ.card := by
    rw [d.card_finsetJ]
    have h1 : 2 ≤ 2 ^ (n - 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 4 ≤ 2 ^ n := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn2
    have h2sub : 3 ≤ 2 ^ n - 1 := by omega
    calc 1 < 2 * 3 := by norm_num
      _ ≤ 2 ^ (n - 1) * (2 ^ n - 1) := Nat.mul_le_mul h1 h2sub
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hcard
  by_cases hu0 : u = 0
  · exact ⟨v, (d.mem_finsetJCircle_iff v).mpr
      ⟨(d.mem_finsetJ_iff v).mp hv, fun h ↦ huv (hu0.trans h.symm)⟩⟩
  · exact ⟨u, (d.mem_finsetJCircle_iff u).mpr ⟨(d.mem_finsetJ_iff u).mp hu, hu0⟩⟩

/-- Two-qubit anti-commutator identity $\{J^\circ, J^\circ\} = \{0\}$ for $n = 2$. -/
theorem GenPurityData.setAntiComm_jCircle_of_eq_two {n : ℕ} (d : GenPurityData n) (hn2 : n = 2) :
    setAntiComm (d.finsetJCircle : Set (SympVec n)) (d.finsetJCircle : Set (SympVec n)) = {0} := by
  ext w; rw [mem_setAntiComm_iff, Set.mem_singleton_iff]; constructor
  · rintro ⟨u, hu, v, hv, hω, rfl⟩
    rw [Finset.mem_coe, d.mem_finsetJCircle_iff] at hu hv
    have hcard : (subsetCommutant d.finsetJ u).card = 2 := by
      rw [d.card_subsetCommutant_finsetJ_of_mem_setJ hu.1 hu.2, hn2]; norm_num
    have hpair_sub : ({0, u} : Finset (SympVec n)) ⊆ subsetCommutant d.finsetJ u := by
      intro x hx; rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [mem_subsetCommutant_iff, d.mem_finsetJ_iff]
      rcases hx with rfl | hxu
      · exact ⟨d.zero_mem_setJ, sympOmega_zero_right u⟩
      · rw [hxu]; exact ⟨hu.1, sympOmega_self u⟩
    have hpair_card : ({0, u} : Finset (SympVec n)).card = 2 := Finset.card_pair hu.2.symm
    have heq : subsetCommutant d.finsetJ u = {0, u} :=
      (Finset.eq_of_subset_of_card_le hpair_sub (by omega)).symm
    have hv_mem : v ∈ ({0, u} : Finset (SympVec n)) :=
      heq ▸ (mem_subsetCommutant_iff d.finsetJ u v).mpr ⟨(d.mem_finsetJ_iff v).mpr hv.1, hω⟩
    rw [Finset.mem_insert, Finset.mem_singleton] at hv_mem
    rcases hv_mem with hv0 | hvu
    · exact absurd hv0 hv.2
    · rw [hvu]; exact sympVec_add_self u
  · rintro rfl; obtain ⟨u, hu⟩ := exists_mem_finsetJCircle d (by omega)
    exact ⟨u, hu, u, hu, sympOmega_self u, sympVec_add_self u⟩

/-- Sharp anti-commutator identity $\{J^\circ, J^\circ\} = J$ for $n \ge 3$. -/
theorem GenPurityData.setAntiComm_jCircle_of_three_le {n : ℕ} (d : GenPurityData n)
    (hn3 : 3 ≤ n) :
    setAntiComm (d.finsetJCircle : Set (SympVec n)) (d.finsetJCircle : Set (SympVec n)) =
      d.setJ := by
  ext w; rw [mem_setAntiComm_iff]; constructor
  · rintro ⟨u, hu, v, hv, hω, rfl⟩
    rw [Finset.mem_coe, d.mem_finsetJCircle_iff] at hu hv
    rw [← d.setAntiComm_setJ_setJ, mem_setAntiComm_iff]; exact ⟨u, hu.1, v, hv.1, hω, rfl⟩
  · intro hw
    by_cases hw0 : w = 0
    · subst hw0; obtain ⟨u, hu⟩ := exists_mem_finsetJCircle d (by omega)
      exact ⟨u, hu, u, hu, sympOmega_self u, sympVec_add_self u⟩
    · have hcard : 2 < (subsetCommutant d.finsetJ w).card := by
        rw [d.card_subsetCommutant_finsetJ_of_mem_setJ hw hw0]
        have h4 : 4 ≤ 2 ^ (n - 1) := by
          calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
        have h3 : 3 ≤ 2 ^ (n - 1) - 1 := by omega
        calc 2 < 4 * 3 := by norm_num
          _ ≤ 2 ^ (n - 1) * (2 ^ (n - 1) - 1) := Nat.mul_le_mul h4 h3
      have hpair_card : ({0, w} : Finset (SympVec n)).card = 2 := Finset.card_pair (Ne.symm hw0)
      have hlt : ({0, w} : Finset (SympVec n)).card < (subsetCommutant d.finsetJ w).card := by
        omega
      obtain ⟨u, huComm, huNot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      rw [Finset.mem_insert, Finset.mem_singleton, not_or] at huNot
      rw [mem_subsetCommutant_iff, d.mem_finsetJ_iff] at huComm
      have hvJ : w + u ∈ d.setJ := by
        rw [← d.phiZeroOne_eq_zero_iff, d.phiZeroOne_add, (d.phiZeroOne_eq_zero_iff w).mpr hw,
          (d.phiZeroOne_eq_zero_iff u).mpr huComm.1, huComm.2]; simp
      have hv0 : w + u ≠ 0 := fun h0 ↦ huNot.2 ((sympVec_add_eq_zero_iff w u).mp h0).symm
      refine ⟨u, Finset.mem_coe.mpr ((d.mem_finsetJCircle_iff u).mpr ⟨huComm.1, huNot.1⟩),
        w + u, Finset.mem_coe.mpr ((d.mem_finsetJCircle_iff (w + u)).mpr ⟨hvJ, hv0⟩),
        by rw [sympOmega_add_right, sympOmega_comm u w, huComm.2, sympOmega_self, add_zero],
        by rw [add_comm w u, ← add_assoc, sympVec_add_self, zero_add]⟩

/-- Counterexample showing $[J, L] \ne J$ for every $n \ge 1$ because $0 \in J \setminus [J, L]$. -/
theorem GenPurityData.setComm_setJ_setL_ne_setJ {n : ℕ} (d : GenPurityData n) :
    setComm d.setJ d.setL ≠ d.setJ := by
  intro heq
  have h0 : (0 : SympVec n) ∈ d.setJ := d.zero_mem_setJ
  rw [← heq, mem_setComm_iff] at h0
  rcases h0 with ⟨u, _, v, _, hω, huv⟩
  rw [(sympVec_add_eq_zero_iff u v).mp huv, sympOmega_self] at hω; exact zero_ne_one hω

/-- Counterexample showing $\{J^\circ, J^\circ\} \ne J^\circ$ for every $n \ge 2$ because
$0 \in \{J^\circ, J^\circ\} \setminus J^\circ$. -/
theorem GenPurityData.setAntiComm_jCircle_ne_jCircle {n : ℕ} (d : GenPurityData n)
    (hn2 : 2 ≤ n) :
    setAntiComm (d.finsetJCircle : Set (SympVec n)) (d.finsetJCircle : Set (SympVec n)) ≠
      (d.finsetJCircle : Set (SympVec n)) := by
  intro heq
  obtain ⟨u, hu⟩ := exists_mem_finsetJCircle d hn2
  have h0 : (0 : SympVec n) ∈ setAntiComm (d.finsetJCircle : Set (SympVec n))
      (d.finsetJCircle : Set (SympVec n)) := by
    rw [mem_setAntiComm_iff]; exact ⟨u, hu, u, hu, sympOmega_self u, sympVec_add_self u⟩
  rw [heq, Finset.mem_coe, d.mem_finsetJCircle_iff] at h0; exact h0.2 rfl

/-- Distinct-pair anti-commutator closure on $J^\circ$: for $n \ge 3$, products of *distinct*
commuting elements in $J^\circ$ equal $J^\circ$. -/
theorem GenPurityData.setAntiComm_distinct_jCircle_of_three_le {n : ℕ} (d : GenPurityData n)
    (hn3 : 3 ≤ n) :
    {w : SympVec n | ∃ u ∈ d.finsetJCircle, ∃ v ∈ d.finsetJCircle,
      u ≠ v ∧ sympOmega u v = 0 ∧ u + v = w} = (d.finsetJCircle : Set (SympVec n)) := by
  ext w
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, d.mem_finsetJCircle_iff]
  constructor
  · rintro ⟨u, ⟨huJ, _⟩, v, ⟨hvJ, _⟩, huv, hω, rfl⟩
    refine ⟨?_, fun h0 ↦ huv ((sympVec_add_eq_zero_iff u v).mp h0)⟩
    rw [← d.setAntiComm_setJ_setJ, mem_setAntiComm_iff]
    exact ⟨u, huJ, v, hvJ, hω, rfl⟩
  · rintro ⟨hwJ, hw0⟩
    have hcard : 2 < (subsetCommutant d.finsetJ w).card := by
      rw [d.card_subsetCommutant_finsetJ_of_mem_setJ hwJ hw0]
      have h4 : 4 ≤ 2 ^ (n - 1) := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have h3 : 3 ≤ 2 ^ (n - 1) - 1 := by omega
      calc 2 < 4 * 3 := by norm_num
        _ ≤ 2 ^ (n - 1) * (2 ^ (n - 1) - 1) := Nat.mul_le_mul h4 h3
    have hpair_card : ({0, w} : Finset (SympVec n)).card = 2 := Finset.card_pair (Ne.symm hw0)
    have hlt : ({0, w} : Finset (SympVec n)).card < (subsetCommutant d.finsetJ w).card := by omega
    obtain ⟨u, huComm, huNot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at huNot
    rw [mem_subsetCommutant_iff, d.mem_finsetJ_iff] at huComm
    have hvJ : w + u ∈ d.setJ := by
      rw [← d.phiZeroOne_eq_zero_iff, d.phiZeroOne_add, (d.phiZeroOne_eq_zero_iff w).mpr hwJ,
        (d.phiZeroOne_eq_zero_iff u).mpr huComm.1, huComm.2]; simp
    have hv0 : w + u ≠ 0 := fun h0 ↦ huNot.2 ((sympVec_add_eq_zero_iff w u).mp h0).symm
    have huv : u ≠ w + u := fun heq ↦ hw0 <| by
      have h1 := congrArg (· + u) heq
      simpa [add_assoc, sympVec_add_self] using h1.symm
    exact ⟨u, ⟨huComm.1, huNot.1⟩, w + u, ⟨hvJ, hv0⟩, huv,
      by rw [sympOmega_add_right, sympOmega_comm u w, huComm.2, sympOmega_self, add_zero],
      by rw [add_comm w u, ← add_assoc, sympVec_add_self, zero_add]⟩

end Papers.arxiv_2607_24987
