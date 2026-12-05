module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miroslav Korbelář, Jiří Tolar, "Structure
   of Clifford groups of composite finite quantum systems", arXiv:2606.08215 (v1),
   https://arxiv.org/abs/2606.08215. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_08215.CliffordAction
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.Ring

/-!
# Kernels of the Symplectic Projections $\overline{\pi}$ and $\pi$

This module establishes the kernel identifications of Theorem 2.2 (`\label{theorem_1}`) and
Section 3 of `arXiv:2606.08215v1`:
* $\ker(\overline{\pi}) = \overline{\mathcal{H}}_d$;
* Construction of `cliffordToProjClifford : cliffordGroup d →* projCliffordGroup d` and
  `cliffordToSp : cliffordGroup d →* Sp d`;
* $\ker(\pi) = \mathcal{H}_d$.

All results in this module are proved unconditionally under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2606.08215».exists_zpow_omega_of_pow_eq_one`: any complex $n$-th root of unity
  is a power of $\omega_n$.
* `Papers.«arxiv-2606.08215».mem_ker_projCliffordToSp_iff`: kernel identification
  $\ker(\overline{\pi}) = \overline{\mathcal{H}}_d$.
* `Papers.«arxiv-2606.08215».cliffordToProjClifford`,
  `Papers.«arxiv-2606.08215».cliffordToSp`: projection maps
  $\mathcal{C}_d \to^* \overline{\mathcal{C}}_d$ and $\pi : \mathcal{C}_d \to^* \mathrm{Sp}_d$.
* `Papers.«arxiv-2606.08215».mem_ker_cliffordToSp_iff`: kernel identification
  $\ker(\pi) = \mathcal{H}_d$.

## Source correspondence

* `arXiv:2606.08215v1`, Section 2 (lines 250–273): Theorem 2.2 (`\label{theorem_1}`) kernel
  characterization $\ker(\overline{\pi}) = \overline{\mathcal{H}}_d$.
* `arXiv:2606.08215v1`, Section 3 (lines 334–335): $\pi(U) = \overline{\pi}(\mathrm{Ad}_U)$
  and $\ker(\pi) = \mathcal{H}_d$.
-/

public section

namespace Papers.arxiv_2606_08215

open scoped Matrix

/-- Any complex $n$-th root of unity equals $\omega_n^r$ for some integer $r \in \mathbb{Z}$. -/
theorem exists_zpow_omega_of_pow_eq_one {n : ℕ} [NeZero n] {z : ℂ} (hz : z ^ n = 1) :
    ∃ r : ℤ, z = (omega n) ^ r := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hnorm : ‖z‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hz (NeZero.ne n)
  obtain ⟨θ, hθ⟩ := (Complex.norm_eq_one_iff z).mp hnorm
  have hexp : Complex.exp ((n : ℂ) * ((θ : ℂ) * Complex.I)) = 1 := by
    rw [Complex.exp_nat_mul, hθ, hz]
  obtain ⟨r, hr⟩ := Complex.exp_eq_one_iff.mp hexp
  refine ⟨r, ?_⟩
  rw [omega_def, ← Complex.exp_int_mul, ← hθ]
  congr 1
  apply mul_left_cancel₀ hn0
  calc
    (n : ℂ) * ((θ : ℂ) * Complex.I) = (r : ℂ) * (2 * Real.pi * Complex.I) := hr
    _ = (n : ℂ) * ((r : ℂ) * (2 * Real.pi * Complex.I) / n) := (mul_div_cancel₀ _ hn0).symm
    _ = (n : ℂ) * ((r : ℂ) * (2 * Real.pi * Complex.I / n)) := by ring

/-- Kernel identification of $\overline{\pi}$: $\ker(\overline{\pi}) = \overline{\mathcal{H}}_d$. -/
theorem mem_ker_projCliffordToSp_iff {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)]
    (φ : projCliffordGroup d) :
    φ ∈ (projCliffordToSp d).ker ↔ φ.1 ∈ projHeisenbergGroup d := by
  rw [MonoidHom.mem_ker, projCliffordToSp_eq_iff]
  constructor
  · intro hact
    rw [isSympAction_def] at hact
    rcases (mem_projCliffordGroup_iff d φ.1).mp φ.2 with ⟨U, _, hU⟩
    let e : Fin k → Fin k → ℤ := fun j ↦ Pi.single j 1
    have hconj : ∀ a b : Fin k → ℤ, ∃ χ : unitary ℂ,
        U * weylOp d a b * U⁻¹ = scalarUnit (MultiIdx d) χ * weylOp d a b := by
      intro a b
      obtain ⟨χ, hχ⟩ := hact 1 (by rw [Sp.one_val, SQuot.mk_one]) a b
      rw [SMat.actFst_one, SMat.actSnd_one, ← hU] at hχ
      refine ⟨χ, Subtype.ext ?_⟩
      simpa [adUnit_apply, Submonoid.coe_mul] using hχ
    have hexU : ∀ j : Fin k, ∃ u v : ℤ,
        (U * weylOp d (e j) 0 * U⁻¹ =
          scalarUnit (MultiIdx d) ⟨(omega (d j)) ^ v, omega_zpow_mem_unitary (d j) _⟩ *
            weylOp d (e j) 0) ∧
        (U * weylOp d 0 (e j) * U⁻¹ =
          scalarUnit (MultiIdx d) ⟨(omega (d j)) ^ (-u), omega_zpow_mem_unitary (d j) _⟩ *
            weylOp d 0 (e j)) := by
      intro j
      obtain ⟨χP, hχP⟩ := hconj (e j) 0
      obtain ⟨χQ, hχQ⟩ := hconj 0 (e j)
      have hP_pow : (scalarUnit (MultiIdx d) χP * weylOp d (e j) 0) ^ (d j) = 1 := by
        rw [← hχP, conj_pow, (weylOp_basis_pow_card d j).1, mul_one, mul_inv_cancel]
      rw [scalarUnit_mul_pow, (weylOp_basis_pow_card d j).1, mul_one, ← scalarUnit_one] at hP_pow
      have hχP_pow : χP.1 ^ (d j) = 1 := by
        have h := congrArg Subtype.val
          (@scalarUnit_injective (MultiIdx d) _ _ ⟨fun _ ↦ 0⟩ _ _ hP_pow)
        simpa using h
      have hQ_pow : (scalarUnit (MultiIdx d) χQ * weylOp d 0 (e j)) ^ (d j) = 1 := by
        rw [← hχQ, conj_pow, (weylOp_basis_pow_card d j).2, mul_one, mul_inv_cancel]
      rw [scalarUnit_mul_pow, (weylOp_basis_pow_card d j).2, mul_one, ← scalarUnit_one] at hQ_pow
      have hχQ_pow : χQ.1 ^ (d j) = 1 := by
        have h := congrArg Subtype.val
          (@scalarUnit_injective (MultiIdx d) _ _ ⟨fun _ ↦ 0⟩ _ _ hQ_pow)
        simpa using h
      obtain ⟨v0, hv0⟩ := exists_zpow_omega_of_pow_eq_one hχP_pow
      obtain ⟨u0, hu0⟩ := exists_zpow_omega_of_pow_eq_one hχQ_pow
      refine ⟨-u0, v0, ?_, ?_⟩
      · rw [hχP]
        congr 2
        exact Subtype.ext hv0
      · rw [neg_neg, hχQ]
        congr 2
        exact Subtype.ext hu0
    choose u v huv using hexU
    have hagree : Set.EqOn (adUnit U) (adUnit (weylOp d u v))
        (Set.range fun p : (Fin k → ℤ) × (Fin k → ℤ) ↦ (weylOp d p.1 p.2).1) := by
      rintro _ ⟨⟨a, b⟩, rfl⟩
      have had_mul : ∀ a₁ b₁ a₂ b₂ : Fin k → ℤ,
          adUnit U (weylOp d a₁ b₁).1 = adUnit (weylOp d u v) (weylOp d a₁ b₁).1 →
          adUnit U (weylOp d a₂ b₂).1 = adUnit (weylOp d u v) (weylOp d a₂ b₂).1 →
          adUnit U (weylOp d (a₁ + a₂) (b₁ + b₂)).1 =
            adUnit (weylOp d u v) (weylOp d (a₁ + a₂) (b₁ + b₂)).1 := by
        intro a₁ b₁ a₂ b₂ h1 h2
        let w : unitary ℂ :=
          ⟨∏ i, (omega (d i)) ^ (a₂ i * b₁ i),
            Submonoid.prod_mem _ fun i _ ↦ omega_zpow_mem_unitary (d i) _⟩
        have hw : (weylOp d (a₁ + a₂) (b₁ + b₂)).1 =
            w.1⁻¹ • ((weylOp d a₁ b₁).1 * (weylOp d a₂ b₂).1) := by
          have hmul := congrArg Subtype.val (weylOp_mul d a₁ b₁ a₂ b₂)
          have hmul' : (weylOp d a₁ b₁).1 * (weylOp d a₂ b₂).1 =
              w.1 • (weylOp d (a₁ + a₂) (b₁ + b₂)).1 := by
            simpa [Submonoid.coe_mul, scalarUnit_val, smul_mul_assoc] using hmul
          rw [hmul', smul_smul, ← Unitary.coe_inv, ← Submonoid.coe_mul, inv_mul_cancel,
            OneMemClass.coe_one, one_smul]
        have hsmul_U : ∀ (c : ℂ) X, adUnit U (c • X) = c • adUnit U X := fun c X ↦ by
          simp [adUnit_apply]
        have hsmul_W : ∀ (c : ℂ) X,
            adUnit (weylOp d u v) (c • X) = c • adUnit (weylOp d u v) X := fun c X ↦ by
          simp [adUnit_apply]
        rw [hw, hsmul_U, hsmul_W, map_mul, map_mul, h1, h2]
      have had_neg : ∀ a₁ b₁ : Fin k → ℤ,
          adUnit U (weylOp d a₁ b₁).1 = adUnit (weylOp d u v) (weylOp d a₁ b₁).1 →
          adUnit U (weylOp d (-a₁) (-b₁)).1 = adUnit (weylOp d u v) (weylOp d (-a₁) (-b₁)).1 := by
        intro a₁ b₁ h1
        let w : unitary ℂ :=
          ⟨∏ i, (omega (d i)) ^ (a₁ i * b₁ i),
            Submonoid.prod_mem _ fun i _ ↦ omega_zpow_mem_unitary (d i) _⟩
        have hw : (weylOp d (-a₁) (-b₁)).1 = w.1⁻¹ • ((weylOp d a₁ b₁)⁻¹).1 := by
          have hinv := congrArg Subtype.val (weylOp_inv d a₁ b₁)
          have hinv' : ((weylOp d a₁ b₁)⁻¹).1 = w.1 • (weylOp d (-a₁) (-b₁)).1 := by
            simpa [Submonoid.coe_mul, scalarUnit_val, smul_mul_assoc] using hinv
          rw [hinv', smul_smul, ← Unitary.coe_inv, ← Submonoid.coe_mul, inv_mul_cancel,
            OneMemClass.coe_one, one_smul]
        have hinv_eq : ((weylOp d a₁ b₁)⁻¹).1 * (weylOp d a₁ b₁).1 = 1 := by
          rw [← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one]
        have hinv_eq2 : (weylOp d a₁ b₁).1 * ((weylOp d a₁ b₁)⁻¹).1 = 1 := by
          rw [← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one]
        have hsmul_U : ∀ (c : ℂ) X, adUnit U (c • X) = c • adUnit U X := fun c X ↦ by
          simp [adUnit_apply]
        have hsmul_W : ∀ (c : ℂ) X,
            adUnit (weylOp d u v) (c • X) = c • adUnit (weylOp d u v) X := fun c X ↦ by
          simp [adUnit_apply]
        have hinv_U : adUnit U (((weylOp d a₁ b₁)⁻¹).1) =
            adUnit (weylOp d u v) (((weylOp d a₁ b₁)⁻¹).1) := by
          calc
            adUnit U (((weylOp d a₁ b₁)⁻¹).1)
                = adUnit U (((weylOp d a₁ b₁)⁻¹).1) * 1 := (mul_one _).symm
            _ = adUnit U (((weylOp d a₁ b₁)⁻¹).1) *
                  (adUnit (weylOp d u v) (weylOp d a₁ b₁).1 *
                    adUnit (weylOp d u v) (((weylOp d a₁ b₁)⁻¹).1)) := by
              rw [← map_mul, hinv_eq2, map_one]
            _ = (adUnit U (((weylOp d a₁ b₁)⁻¹).1) * adUnit U (weylOp d a₁ b₁).1) *
                  adUnit (weylOp d u v) (((weylOp d a₁ b₁)⁻¹).1) := by
              rw [← h1, mul_assoc]
            _ = adUnit (weylOp d u v) (((weylOp d a₁ b₁)⁻¹).1) := by
              rw [← map_mul, hinv_eq, map_one, one_mul]
        rw [hw, hsmul_U, hsmul_W, hinv_U]
      have had_zsmul : ∀ (m : ℤ) {a₁ b₁},
          adUnit U (weylOp d a₁ b₁).1 = adUnit (weylOp d u v) (weylOp d a₁ b₁).1 →
          adUnit U (weylOp d (fun i ↦ m * a₁ i) (fun i ↦ m * b₁ i)).1 =
            adUnit (weylOp d u v) (weylOp d (fun i ↦ m * a₁ i) (fun i ↦ m * b₁ i)).1 := by
        intro m a₁ b₁ h1
        have hnat : ∀ n : ℕ,
            adUnit U (weylOp d (fun i ↦ (n : ℤ) * a₁ i) (fun i ↦ (n : ℤ) * b₁ i)).1 =
              adUnit (weylOp d u v)
                (weylOp d (fun i ↦ (n : ℤ) * a₁ i) (fun i ↦ (n : ℤ) * b₁ i)).1 := by
          intro n
          induction n with
          | zero =>
            simp only [Nat.cast_zero, zero_mul]
            have hz0 : (fun _ : Fin k ↦ (0 : ℤ)) = 0 := rfl
            rw [hz0, weylOp_zero, Submonoid.coe_one, map_one, map_one]
          | succ n ih =>
            have ha : (fun i ↦ ((n + 1 : ℕ) : ℤ) * a₁ i) = (fun i ↦ (n : ℤ) * a₁ i) + a₁ := by
              ext i; simp only [Pi.add_apply]; push_cast; ring
            have hb : (fun i ↦ ((n + 1 : ℕ) : ℤ) * b₁ i) = (fun i ↦ (n : ℤ) * b₁ i) + b₁ := by
              ext i; simp only [Pi.add_apply]; push_cast; ring
            rw [ha, hb]
            exact had_mul _ _ _ _ ih h1
        rcases Int.natAbs_eq m with hm | hm
        · rw [hm]; exact hnat m.natAbs
        · have ha : (fun i ↦ m * a₁ i) = -(fun i ↦ (m.natAbs : ℤ) * a₁ i) := by
            ext i; rw [hm]; simp [neg_mul]
          have hb : (fun i ↦ m * b₁ i) = -(fun i ↦ (m.natAbs : ℤ) * b₁ i) := by
            ext i; rw [hm]; simp [neg_mul]
          rw [ha, hb]
          exact had_neg _ _ (hnat m.natAbs)
      have had_genP : ∀ j : Fin k,
          adUnit U (weylOp d (e j) 0).1 = adUnit (weylOp d u v) (weylOp d (e j) 0).1 := by
        intro j
        have hph : (⟨∏ i, (omega (d i)) ^ (e j i * v i - u i * (0 : Fin k → ℤ) i),
            Submonoid.prod_mem _ fun i _ ↦ omega_zpow_mem_unitary (d i) _⟩ : unitary ℂ) =
            ⟨(omega (d j)) ^ (v j), omega_zpow_mem_unitary (d j) _⟩ := by
          apply Subtype.ext
          dsimp only
          rw [Finset.prod_eq_single j]
          · simp [e]
          · intro i _ hij
            simp [e, hij]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        have hW : weylOp d u v * weylOp d (e j) 0 * (weylOp d u v)⁻¹ =
            scalarUnit (MultiIdx d) ⟨(omega (d j)) ^ (v j), omega_zpow_mem_unitary (d j) _⟩ *
              weylOp d (e j) 0 := by
          rw [weylOp_comm d u v (e j) 0, hph, mul_assoc (scalarUnit _ _),
            mul_assoc (weylOp d (e j) 0), mul_inv_cancel, mul_one]
        have heq := (huv j).1.trans hW.symm
        simpa [adUnit_apply, Submonoid.coe_mul] using congrArg Subtype.val heq
      have had_genQ : ∀ j : Fin k,
          adUnit U (weylOp d 0 (e j)).1 = adUnit (weylOp d u v) (weylOp d 0 (e j)).1 := by
        intro j
        have hph : (⟨∏ i, (omega (d i)) ^ ((0 : Fin k → ℤ) i * v i - u i * e j i),
            Submonoid.prod_mem _ fun i _ ↦ omega_zpow_mem_unitary (d i) _⟩ : unitary ℂ) =
            ⟨(omega (d j)) ^ (-u j), omega_zpow_mem_unitary (d j) _⟩ := by
          apply Subtype.ext
          dsimp only
          rw [Finset.prod_eq_single j]
          · simp [e]
          · intro i _ hij
            simp [e, hij]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        have hW : weylOp d u v * weylOp d 0 (e j) * (weylOp d u v)⁻¹ =
            scalarUnit (MultiIdx d) ⟨(omega (d j)) ^ (-u j), omega_zpow_mem_unitary (d j) _⟩ *
              weylOp d 0 (e j) := by
          rw [weylOp_comm d u v 0 (e j), hph, mul_assoc (scalarUnit _ _),
            mul_assoc (weylOp d 0 (e j)), mul_inv_cancel, mul_one]
        have heq := (huv j).2.trans hW.symm
        simpa [adUnit_apply, Submonoid.coe_mul] using congrArg Subtype.val heq
      have hsum : ∀ s : Finset (Fin k),
          adUnit U (weylOp d (fun i ↦ ∑ j ∈ s, a j * e j i)
              (fun i ↦ ∑ j ∈ s, b j * e j i)).1 =
            adUnit (weylOp d u v) (weylOp d (fun i ↦ ∑ j ∈ s, a j * e j i)
              (fun i ↦ ∑ j ∈ s, b j * e j i)).1 := by
        intro s
        induction s using Finset.induction with
        | empty =>
          simp only [Finset.sum_empty]
          have hz0 : (fun _ : Fin k ↦ (0 : ℤ)) = 0 := rfl
          rw [hz0, weylOp_zero, Submonoid.coe_one, map_one, map_one]
        | insert j s hj ih =>
          have ha : (fun i ↦ ∑ r ∈ insert j s, a r * e r i) =
              (fun i ↦ a j * e j i) + (fun i ↦ ∑ r ∈ s, a r * e r i) := by
            ext i; simp [Finset.sum_insert hj]
          have hb : (fun i ↦ ∑ r ∈ insert j s, b r * e r i) =
              (fun i ↦ b j * e j i) + (fun i ↦ ∑ r ∈ s, b r * e r i) := by
            ext i; simp [Finset.sum_insert hj]
          rw [ha, hb]
          have hz0a : (fun i ↦ a j * (0 : Fin k → ℤ) i) = 0 := by ext i; simp
          have hz0b : (fun i ↦ b j * (0 : Fin k → ℤ) i) = 0 := by ext i; simp
          have hPj : adUnit U (weylOp d (fun i ↦ a j * e j i) 0).1 =
              adUnit (weylOp d u v) (weylOp d (fun i ↦ a j * e j i) 0).1 := by
            have h1 := had_zsmul (a j) (had_genP j)
            rwa [hz0a] at h1
          have hQj : adUnit U (weylOp d 0 (fun i ↦ b j * e j i)).1 =
              adUnit (weylOp d u v) (weylOp d 0 (fun i ↦ b j * e j i)).1 := by
            have h1 := had_zsmul (b j) (had_genQ j)
            rwa [hz0b] at h1
          have hPQj := had_mul _ _ _ _ hPj hQj
          simp only [add_zero, zero_add] at hPQj
          exact had_mul _ _ _ _ hPQj ih
      have ha_univ : (fun i ↦ ∑ j : Fin k, a j * e j i) = a := by
        ext i; simp [e, Pi.single_apply, Finset.sum_ite_eq]
      have hb_univ : (fun i ↦ ∑ j : Fin k, b j * e j i) = b := by
        ext i; simp [e, Pi.single_apply, Finset.sum_ite_eq]
      have hu := hsum Finset.univ
      rwa [ha_univ, hb_univ] at hu
    have had_eq := (eqOn_weylOp_iff_adUnit_eq d U (weylOp d u v)).mp hagree
    rw [← hU, had_eq]
    exact (mem_projHeisenbergGroup_iff d _).mpr
      ⟨weylOp d u v, weylOp_mem_heisenbergGroup d u v, rfl⟩
  · intro hmem
    rcases (mem_projHeisenbergGroup_iff d φ.1).mp hmem with ⟨H, hH, hH_eq⟩
    rcases (mem_heisenbergGroup_iff d H).mp hH with ⟨z, u, v, rfl⟩
    refine isSympAction_of_rep d (H := 1) (by rw [Sp.one_val, SQuot.mk_one]) fun a b ↦ ?_
    refine ⟨⟨∏ i, (omega (d i)) ^ (a i * v i - u i * b i),
      Submonoid.prod_mem _ fun i _ ↦ omega_zpow_mem_unitary (d i) _⟩, ?_⟩
    rw [SMat.actFst_one, SMat.actSnd_one, ← hH_eq, map_mul, adUnit_scalarUnit, one_mul]
    have hconj : weylOp d u v * weylOp d a b * (weylOp d u v)⁻¹ =
        scalarUnit (MultiIdx d)
          ⟨∏ i, (omega (d i)) ^ (a i * v i - u i * b i),
            Submonoid.prod_mem _ fun i _ ↦ omega_zpow_mem_unitary (d i) _⟩ *
          weylOp d a b := by
      rw [weylOp_comm d u v a b, mul_assoc (scalarUnit (MultiIdx d) _), mul_assoc (weylOp d a b),
        mul_inv_cancel, mul_one]
    simpa [adUnit_apply, Submonoid.coe_mul] using congrArg Subtype.val hconj

/-- Restriction of $\mathrm{Ad} : \mathrm{U}(N) \to^* \mathrm{Aut}(\mathrm{M}_N(\mathbb{C}))$
to $\mathcal{C}_d \to^* \overline{\mathcal{C}}_d$. -/
noncomputable def cliffordToProjClifford {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)] :
    cliffordGroup d →* projCliffordGroup d where
  toFun U := ⟨adUnit U.1, (mem_projCliffordGroup_iff d _).mpr ⟨U.1, U.2, rfl⟩⟩
  map_one' := Subtype.ext (map_one adUnit)
  map_mul' _ _ := Subtype.ext (map_mul adUnit _ _)

/-- Surjectivity of `cliffordToProjClifford d : cliffordGroup d →* projCliffordGroup d`. -/
theorem cliffordToProjClifford_surjective {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)] :
    Function.Surjective (cliffordToProjClifford d) := by
  rintro ⟨φ, hφ⟩
  rcases (mem_projCliffordGroup_iff d φ).mp hφ with ⟨U, hU, rfl⟩
  exact ⟨⟨U, hU⟩, rfl⟩

/-- Canonical symplectic projection $\pi : \mathcal{C}_d \to^* \mathrm{Sp}_d$ defined by
$\pi(U) = \overline{\pi}(\mathrm{Ad}_U)$. -/
noncomputable def cliffordToSp {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)] :
    cliffordGroup d →* Sp d :=
  (projCliffordToSp d).comp (cliffordToProjClifford d)

/-- Evaluation formula $\pi(U) = \overline{\pi}(\mathrm{Ad}_U)$. -/
@[simp]
theorem cliffordToSp_apply {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)]
    (U : cliffordGroup d) :
    cliffordToSp d U = projCliffordToSp d (cliffordToProjClifford d U) := by rfl

/-- Kernel identification of $\pi$: $\ker(\pi) = \mathcal{H}_d$. -/
theorem mem_ker_cliffordToSp_iff {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)]
    (U : cliffordGroup d) :
    U ∈ (cliffordToSp d).ker ↔ U.1 ∈ heisenbergGroup d := by
  rw [MonoidHom.mem_ker, cliffordToSp_apply, ← MonoidHom.mem_ker,
    mem_ker_projCliffordToSp_iff]
  exact adUnit_mem_projHeisenbergGroup_iff d U.1

end Papers.arxiv_2606_08215
