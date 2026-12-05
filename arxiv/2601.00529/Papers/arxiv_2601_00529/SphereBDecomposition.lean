module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daewoong Cheong, Hunseok Kang, Jinbeom Kim,
   "The Mattila-Sjölin problem for the k-distance over a finite field", arXiv:2601.00529,
   https://arxiv.org/abs/2601.00529. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_00529.KDistEstimates

/-!
# Section 5 Combinatorial Decomposition of the $B$-Term Sum

This module formalizes the Section 5(ii) combinatorial decomposition of
`∑ m, ‖vecFourier e 1_E m‖ ^ 2 * sphereTermBReal d k m` in Cheong–Kang–Kim, *"The Mattila-Sjölin
problem for the $k$-distance over a finite field"* (`arXiv:2601.00529v1`):

1. Decomposition into $B_{\mathrm{main}}$ (`0 ≤ α ≤ d`) and $B_{\mathrm{auxiliary}}$ (`k ≤ α ≤ d`).
2. Splitting $B_{\mathrm{main}}$ into $B_{m1}$, $B_{m2}$, and $B_{m3}$.
3. Proof that $B_{m2} = 0$ via the $J \subseteq I$, $T = I \setminus J$ binomial cancellation,
together
   with $B_{m1} = 0$ (yielding `\eqref{err}`) and $B_{m3} = |E|^2 / |F|^d$.
4. Auxiliary bound `|B_{auxiliary}| ≤ 2^d |F|^{-k} |E|` and the resulting Section 5
   lower bound on `∑ m, ‖vecFourier e 1_E m‖ ^ 2 * sphereTermBReal d k m`.

## Main declarations

- `Papers.arxiv_2601_00529.bMain`, `Papers.arxiv_2601_00529.bAux`,
  `Papers.arxiv_2601_00529.bM1`, `Papers.arxiv_2601_00529.bM2`,
  `Papers.arxiv_2601_00529.bM3`: Section 5 decomposition sums.
- `Papers.arxiv_2601_00529.sum_normSq_vecFourier_mul_sphereTermB_eq_bMain_add_bAux`:
  `\eqref{mineq}` decomposition identity.
- `Papers.arxiv_2601_00529.bM2_eq_zero`, `Papers.arxiv_2601_00529.bM1_eq_zero`,
  `Papers.arxiv_2601_00529.abs_bM1_le`, `Papers.arxiv_2601_00529.bM3_eq`,
  `Papers.arxiv_2601_00529.bMain_eq_bM1_add_bM2_add_bM3`: evaluation of $B_{\mathrm{main}}$.
- `Papers.arxiv_2601_00529.abs_bAux_le`,
  `Papers.arxiv_2601_00529.sum_normSq_vecFourier_mul_sphereTermB_ge_section5`: `\eqref{aux}`
  and Section 5 lower bound.

## Source correspondence

- `20260101_MS_k-distance_Arxiv.tex` (`arXiv:2601.00529v1`):
  - : `bMain`, `bAux`, `sum_normSq_vecFourier_mul_sphereTermB_eq_bMain_add_bAux`.
  - : `abs_bAux_le`.
  - , : `bM1`, `bM2`, `bM3`, `bMain_eq_bM1_add_bM2_add_bM3`,
    `bM1_eq_zero`, `abs_bM1_le`.
  - , , , , :
    `bM2_eq_zero`.
  - : `bM3_eq`.
  -  (with `2^d` constant inside the $q^{-k}|E|$ error term):
    `sum_normSq_vecFourier_mul_sphereTermB_ge_section5`.
-/

public section

namespace Papers.arxiv_2601_00529

open PaperLib.FiniteFieldDistance Finset

section Section5Decomposition

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Main term $B_{\mathrm{main}}$ (`0 ≤ α ≤ d`) in the Section 5 decomposition of
`∑ m, ‖vecFourier e 1_E m‖ ^ 2 * sphereTermBReal d k m`. -/
noncomputable def bMain (e : AddChar F ℂ) (d : ℕ) (E : Finset (Fin d → F)) : ℝ :=
  ∑ m : Fin d → F,
    ‖vecFourier e (finsetIndicator E) m‖ ^ 2 *
      ∑ α ∈ Finset.range (d + 1),
        ∑ I ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun I ↦ I.card = d - α),
          ((Fintype.card F : ℝ) - 1) ^ zeroCountOn I m *
            (-1 : ℝ) ^ (d - α - zeroCountOn I m)

/-- Definitional formula for `bMain`. -/
theorem bMain_def (e : AddChar F ℂ) (d : ℕ) (E : Finset (Fin d → F)) :
    bMain e d E =
      ∑ m : Fin d → F,
        ‖vecFourier e (finsetIndicator E) m‖ ^ 2 *
          ∑ α ∈ Finset.range (d + 1),
            ∑ I ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun I ↦ I.card = d - α),
              ((Fintype.card F : ℝ) - 1) ^ zeroCountOn I m *
                (-1 : ℝ) ^ (d - α - zeroCountOn I m) := by
  rfl

/-- Auxiliary tail term $B_{\mathrm{auxiliary}}$ (`k ≤ α ≤ d`) in the Section 5 decomposition. -/
noncomputable def bAux (e : AddChar F ℂ) (d k : ℕ) (E : Finset (Fin d → F)) : ℝ :=
  -∑ m : Fin d → F,
    ‖vecFourier e (finsetIndicator E) m‖ ^ 2 *
      ∑ α ∈ Finset.Ico k (d + 1),
        ∑ I ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun I ↦ I.card = d - α),
          ((Fintype.card F : ℝ) - 1) ^ zeroCountOn I m *
            (-1 : ℝ) ^ (d - α - zeroCountOn I m)

/-- Definitional formula for `bAux`. -/
theorem bAux_def (e : AddChar F ℂ) (d k : ℕ) (E : Finset (Fin d → F)) :
    bAux e d k E =
      -∑ m : Fin d → F,
        ‖vecFourier e (finsetIndicator E) m‖ ^ 2 *
          ∑ α ∈ Finset.Ico k (d + 1),
            ∑ I ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun I ↦ I.card = d - α),
              ((Fintype.card F : ℝ) - 1) ^ zeroCountOn I m *
                (-1 : ℝ) ^ (d - α - zeroCountOn I m) := by
  rfl

/-- Subsum $B_{m1}$ (`zeroCount m < d`, `zeroCountOn I m < zeroCount m`) of `bMain`. -/
noncomputable def bM1 (e : AddChar F ℂ) (d : ℕ) (E : Finset (Fin d → F)) : ℝ :=
  ∑ w ∈ Finset.range d,
    ∑ β ∈ Finset.range w,
      ∑ r ∈ Finset.range (d - w + 1),
        ∑ I ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun I ↦ I.card = β + r),
          ∑ m ∈ (Finset.univ : Finset (Fin d → F)).filter
              (fun m ↦ zeroCountOn I m = β ∧ zeroCount m = w),
            ‖vecFourier e (finsetIndicator E) m‖ ^ 2 *
              ((Fintype.card F : ℝ) - 1) ^ β * (-1 : ℝ) ^ r

/-- Definitional formula for `bM1`. -/
theorem bM1_def (e : AddChar F ℂ) (d : ℕ) (E : Finset (Fin d → F)) :
    bM1 e d E =
      ∑ w ∈ Finset.range d,
        ∑ β ∈ Finset.range w,
          ∑ r ∈ Finset.range (d - w + 1),
            ∑ I ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun I ↦ I.card = β + r),
              ∑ m ∈ (Finset.univ : Finset (Fin d → F)).filter
                  (fun m ↦ zeroCountOn I m = β ∧ zeroCount m = w),
                ‖vecFourier e (finsetIndicator E) m‖ ^ 2 *
                  ((Fintype.card F : ℝ) - 1) ^ β * (-1 : ℝ) ^ r := by
  rfl

/-- Subsum $B_{m2}$ (`zeroCount m < d`, `zeroCountOn I m = zeroCount m`) of `bMain`. -/
noncomputable def bM2 (e : AddChar F ℂ) (d : ℕ) (E : Finset (Fin d → F)) : ℝ :=
  ∑ w ∈ Finset.range d,
    ∑ r ∈ Finset.range (d - w + 1),
      ∑ I ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun I ↦ I.card = w + r),
        ∑ m ∈ (Finset.univ : Finset (Fin d → F)).filter
            (fun m ↦ zeroCountOn I m = w ∧ zeroCount m = w),
          ‖vecFourier e (finsetIndicator E) m‖ ^ 2 *
            ((Fintype.card F : ℝ) - 1) ^ w * (-1 : ℝ) ^ r

/-- Definitional formula for `bM2`. -/
theorem bM2_def (e : AddChar F ℂ) (d : ℕ) (E : Finset (Fin d → F)) :
    bM2 e d E =
      ∑ w ∈ Finset.range d,
        ∑ r ∈ Finset.range (d - w + 1),
          ∑ I ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun I ↦ I.card = w + r),
            ∑ m ∈ (Finset.univ : Finset (Fin d → F)).filter
                (fun m ↦ zeroCountOn I m = w ∧ zeroCount m = w),
              ‖vecFourier e (finsetIndicator E) m‖ ^ 2 *
                ((Fintype.card F : ℝ) - 1) ^ w * (-1 : ℝ) ^ r := by
  rfl

/-- Zero-frequency term $B_{m3}$ (`m = 0`) of `bMain`. -/
noncomputable def bM3 (e : AddChar F ℂ) (d : ℕ) (E : Finset (Fin d → F)) : ℝ :=
  ∑ β ∈ Finset.range (d + 1),
    ∑ _I ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun I ↦ I.card = β),
      ‖vecFourier e (finsetIndicator E) (0 : Fin d → F)‖ ^ 2 *
        ((Fintype.card F : ℝ) - 1) ^ β

/-- Definitional formula for `bM3`. -/
theorem bM3_def (e : AddChar F ℂ) (d : ℕ) (E : Finset (Fin d → F)) :
    bM3 e d E =
      ∑ β ∈ Finset.range (d + 1),
        ∑ _I ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun I ↦ I.card = β),
          ‖vecFourier e (finsetIndicator E) (0 : Fin d → F)‖ ^ 2 *
            ((Fintype.card F : ℝ) - 1) ^ β := by
  rfl

/-- Decomposition `∑ m, ‖vecFourier e 1_E m‖ ^ 2 * sphereTermBReal d k m = bMain + bAux` for
`k ≤ d`. -/
theorem sum_normSq_vecFourier_mul_sphereTermB_eq_bMain_add_bAux (e : AddChar F ℂ) {d k : ℕ}
    (hk : k ≤ d) (E : Finset (Fin d → F)) :
    ∑ m : Fin d → F, ‖vecFourier e (finsetIndicator E) m‖ ^ 2 * sphereTermBReal d k m =
      bMain e d E + bAux e d k E := by
  have hsplit (m : Fin d → F) :
      sphereTermBReal d k m +
          ∑ α ∈ Finset.Ico k (d + 1),
            ∑ I ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun I ↦ I.card = d - α),
              ((Fintype.card F : ℝ) - 1) ^ zeroCountOn I m *
                (-1 : ℝ) ^ (d - α - zeroCountOn I m) =
        ∑ α ∈ Finset.range (d + 1),
          ∑ I ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun I ↦ I.card = d - α),
            ((Fintype.card F : ℝ) - 1) ^ zeroCountOn I m *
              (-1 : ℝ) ^ (d - α - zeroCountOn I m) := by
    rw [sphereTermBReal_def]
    have hdisj : Disjoint (Finset.range k) (Finset.Ico k (d + 1)) := by
      rw [Finset.disjoint_left]
      intro α h1 h2
      rw [Finset.mem_range] at h1
      rw [Finset.mem_Ico] at h2
      omega
    have hunion : Finset.range k ∪ Finset.Ico k (d + 1) = Finset.range (d + 1) := by
      rw [Finset.range_eq_Ico, Finset.range_eq_Ico]
      exact Finset.Ico_union_Ico_eq_Ico (Nat.zero_le k) (Nat.le_succ_of_le hk)
    rw [← Finset.sum_union hdisj, hunion]
  rw [bMain_def, bAux_def, ← sub_eq_add_neg, eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← mul_add, hsplit m]

private lemma sum_binom_zeroCountOn {G : Type*} [Zero G] [DecidableEq G] {d : ℕ}
    {m : Fin d → G} {w β : ℕ} (hw : zeroCount m = w) (hwd : w < d) :
    ∑ r ∈ Finset.range (d - w + 1),
      ∑ _I ∈ (Finset.univ : Finset (Finset (Fin d))).filter
          (fun I ↦ I.card = β + r ∧ zeroCountOn I m = β),
        (-1 : ℝ) ^ r = 0 := by
  let Z : Finset (Fin d) := Finset.univ.filter fun i ↦ m i = 0
  have hZcard : Z.card = w := by simpa [Z, zeroCount_def] using hw
  have hZccard : Zᶜ.card = d - w := by rw [Finset.card_compl, Fintype.card_fin, hZcard]
  have hcard (r : ℕ) :
      ((Finset.univ : Finset (Finset (Fin d))).filter
          (fun I ↦ I.card = β + r ∧ zeroCountOn I m = β)).card =
        w.choose β * (d - w).choose r := by
    have hbij :
        ((Finset.univ : Finset (Finset (Fin d))).filter
            (fun I ↦ I.card = β + r ∧ zeroCountOn I m = β)).card =
          (Z.powersetCard β ×ˢ Zᶜ.powersetCard r).card := by
      refine Finset.card_bij (fun I _ ↦ (I ∩ Z, I \ Z)) ?_ ?_ ?_
      · intro I hI
        obtain ⟨_, hIcard, _hIβ⟩ := Finset.mem_filter.mp hI
        have hIZ : I ∩ Z = I.filter fun i ↦ m i = 0 := by ext i; simp [Z]
        have hIZcard : (I ∩ Z).card = β := by rwa [hIZ, ← zeroCountOn_def]
        have hIunion : (I ∩ Z) ∪ (I \ Z) = I := by ext i; simp
        have hdisj : Disjoint (I ∩ Z) (I \ Z) := Finset.disjoint_left.mpr fun _ h1 h2 ↦
          (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
        have hdiff_card : (I \ Z).card = r := by
          have hsum := Finset.card_union_of_disjoint hdisj
          rw [hIunion, hIZcard, hIcard] at hsum
          omega
        refine Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right,
          hIZcard⟩, Finset.mem_powersetCard.mpr ⟨?_, hdiff_card⟩⟩
        intro i hi
        exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp hi).2
      · intro I₁ _ I₂ _ heq
        have h1 : I₁ ∩ Z = I₂ ∩ Z := congrArg Prod.fst heq
        have h2 : I₁ \ Z = I₂ \ Z := congrArg Prod.snd heq
        have hu (I : Finset (Fin d)) : (I ∩ Z) ∪ (I \ Z) = I := by ext i; simp
        rw [← hu I₁, h1, h2, hu I₂]
      · rintro ⟨A, T⟩ hAT
        rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hAT
        rcases hAT with ⟨⟨hAZ, hAcard⟩, ⟨hTZ, hTcard⟩⟩
        have hdisjAT : Disjoint A T := Finset.disjoint_left.mpr fun i hiA hiT ↦
          (Finset.mem_compl.mp (hTZ hiT)) (hAZ hiA)
        have hIZ : (A ∪ T) ∩ Z = A := by
          ext i
          simp only [Finset.mem_inter, Finset.mem_union]
          exact ⟨fun ⟨h, hiZ⟩ ↦ h.elim id (fun hiT ↦ absurd hiZ (Finset.mem_compl.mp (hTZ hiT))),
            fun hiA ↦ ⟨Or.inl hiA, hAZ hiA⟩⟩
        have hIdiff : (A ∪ T) \ Z = T := by
          ext i
          simp only [Finset.mem_sdiff, Finset.mem_union]
          exact ⟨fun ⟨h, hiZ⟩ ↦ h.elim (fun hiA ↦ absurd (hAZ hiA) hiZ) id,
            fun hiT ↦ ⟨Or.inr hiT, Finset.mem_compl.mp (hTZ hiT)⟩⟩
        refine ⟨A ∪ T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, Prod.ext hIZ hIdiff⟩
        · rw [Finset.card_union_of_disjoint hdisjAT, hAcard, hTcard]
        · rw [zeroCountOn_def]
          have heq : (A ∪ T).filter (fun i ↦ m i = 0) = (A ∪ T) ∩ Z := by ext i; simp [Z]
          rw [heq, hIZ, hAcard]
    rw [hbij, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
      hZcard, hZccard]
  have hsum_eq :
      ∑ r ∈ Finset.range (d - w + 1),
          ∑ _I ∈ (Finset.univ : Finset (Finset (Fin d))).filter
              (fun I ↦ I.card = β + r ∧ zeroCountOn I m = β),
            (-1 : ℝ) ^ r =
        (w.choose β : ℝ) *
          ∑ r ∈ Finset.range (d - w + 1),
            (-1 : ℝ) ^ r * (1 : ℝ) ^ (d - w - r) * ((d - w).choose r : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_const, nsmul_eq_mul, hcard r, Nat.cast_mul]
    ring
  rw [hsum_eq, ← add_pow (-1 : ℝ) 1 (d - w)]
  have hdw : d - w ≠ 0 := by omega
  simp [hdw]

private lemma sum_filter_eq_sum_range_binom {d : ℕ} (w : ℕ) (hwd : w < d) (β : ℕ)
    (c : (Fin d → F) → ℝ) :
    ∑ r ∈ Finset.range (d - w + 1),
        ∑ I ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun I ↦ I.card = β + r),
          ∑ m ∈ (Finset.univ : Finset (Fin d → F)).filter
              (fun m ↦ zeroCountOn I m = β ∧ zeroCount m = w),
            c m * (-1 : ℝ) ^ r = 0 := by
  have hswap (r : ℕ) :
      (∑ I ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun I ↦ I.card = β + r),
          ∑ m ∈ (Finset.univ : Finset (Fin d → F)).filter
              (fun m ↦ zeroCountOn I m = β ∧ zeroCount m = w),
            c m * (-1 : ℝ) ^ r) =
        ∑ m ∈ (Finset.univ : Finset (Fin d → F)).filter (fun m ↦ zeroCount m = w),
          c m *
            ∑ _I ∈ (Finset.univ : Finset (Finset (Fin d))).filter
                (fun I ↦ I.card = β + r ∧ zeroCountOn I m = β),
              (-1 : ℝ) ^ r := by
    have hsplit1 :
        (∑ I ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun I ↦ I.card = β + r),
            ∑ m ∈ (Finset.univ : Finset (Fin d → F)).filter
                (fun m ↦ zeroCountOn I m = β ∧ zeroCount m = w),
              c m * (-1 : ℝ) ^ r) =
          ∑ I : Finset (Fin d), ∑ m : Fin d → F,
            if I.card = β + r ∧ zeroCountOn I m = β ∧ zeroCount m = w then
              c m * (-1 : ℝ) ^ r
            else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      split_ifs with hI
      · rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        simp [hI]
      · simp [hI]
    have hsplit2 :
        (∑ m ∈ (Finset.univ : Finset (Fin d → F)).filter (fun m ↦ zeroCount m = w),
            c m *
              ∑ _I ∈ (Finset.univ : Finset (Finset (Fin d))).filter
                  (fun I ↦ I.card = β + r ∧ zeroCountOn I m = β),
                (-1 : ℝ) ^ r) =
          ∑ m : Fin d → F, ∑ I : Finset (Fin d),
            if I.card = β + r ∧ zeroCountOn I m = β ∧ zeroCount m = w then
              c m * (-1 : ℝ) ^ r
            else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      split_ifs with hm
      · rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun I _ ↦ ?_
        by_cases hI : I.card = β + r ∧ zeroCountOn I m = β <;> simp [hI, hm]
      · simp [hm]
    rw [hsplit1, hsplit2, Finset.sum_comm]
  simp_rw [hswap]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  rw [← Finset.mul_sum, sum_binom_zeroCountOn (Finset.mem_filter.mp hm).2 hwd, mul_zero]

/-- Vanishing of $B_{m2}$ ( via  / ): `bM2 e d E = 0`.
-/
theorem bM2_eq_zero (e : AddChar F ℂ) (d : ℕ) (E : Finset (Fin d → F)) :
    bM2 e d E = 0 := by
  rw [bM2_def]
  refine Finset.sum_eq_zero fun w hw ↦ ?_
  exact sum_filter_eq_sum_range_binom w (Finset.mem_range.mp hw) w
    (fun m ↦ ‖vecFourier e (finsetIndicator E) m‖ ^ 2 * ((Fintype.card F : ℝ) - 1) ^ w)

/-- Vanishing of $B_{m1}$ by the same binomial cancellation across $I \setminus Z(m)$:
`bM1 e d E = 0`. -/
theorem bM1_eq_zero (e : AddChar F ℂ) (d : ℕ) (E : Finset (Fin d → F)) :
    bM1 e d E = 0 := by
  rw [bM1_def]
  refine Finset.sum_eq_zero fun w hw ↦ Finset.sum_eq_zero fun β _ ↦ ?_
  exact sum_filter_eq_sum_range_binom w (Finset.mem_range.mp hw) β
    (fun m ↦ ‖vecFourier e (finsetIndicator E) m‖ ^ 2 * ((Fintype.card F : ℝ) - 1) ^ β)

/-- Explicit bound matching `\eqref{err}` for `bM1`. -/
theorem abs_bM1_le (e : AddChar F ℂ) (d : ℕ) (E : Finset (Fin d → F)) :
    |bM1 e d E| ≤ (Fintype.card F : ℝ) ^ (-(d + 1 : ℤ)) * (E.card : ℝ) ^ 2 := by
  rw [bM1_eq_zero, abs_zero]
  positivity

/-- Exact evaluation of $B_{m3}$: `bM3 e d E = |E| ^ 2 / |F| ^ d`. -/
theorem bM3_eq (e : AddChar F ℂ) (d : ℕ) (E : Finset (Fin d → F)) :
    bM3 e d E = (E.card : ℝ) ^ 2 / (Fintype.card F : ℝ) ^ d := by
  rw [bM3_def]
  have hzero :
      ‖vecFourier e (finsetIndicator E) (0 : Fin d → F)‖ ^ 2 =
        (E.card : ℝ) ^ 2 / (Fintype.card F : ℝ) ^ (2 * d) := by
    rw [vecFourier_finsetIndicator_zero_eval]
    have hnorm :
        ‖((E.card : ℂ) / (Fintype.card F : ℂ) ^ d)‖ =
          (E.card : ℝ) / (Fintype.card F : ℝ) ^ d := by
      rw [norm_div, norm_pow, Complex.norm_natCast, Complex.norm_natCast]
    rw [hnorm, div_pow, ← pow_mul, mul_comm d 2]
  have hbinom :
      (∑ β ∈ Finset.range (d + 1),
          ∑ _I ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun I ↦ I.card = β),
            ((Fintype.card F : ℝ) - 1) ^ β) =
        (Fintype.card F : ℝ) ^ d := by
    have hcard (β : ℕ) :
        ((Finset.univ : Finset (Finset (Fin d))).filter (fun I ↦ I.card = β)).card =
          d.choose β := by
      simp [Fintype.card_fin]
    calc ∑ β ∈ Finset.range (d + 1),
            ∑ _I ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun I ↦ I.card = β),
              ((Fintype.card F : ℝ) - 1) ^ β
        = ∑ β ∈ Finset.range (d + 1),
            ((Fintype.card F : ℝ) - 1) ^ β * (1 : ℝ) ^ (d - β) * (d.choose β : ℝ) := by
          refine Finset.sum_congr rfl fun β _ ↦ ?_
          rw [Finset.sum_const, nsmul_eq_mul, hcard β]
          ring
      _ = (((Fintype.card F : ℝ) - 1) + 1) ^ d := (add_pow _ 1 d).symm
      _ = (Fintype.card F : ℝ) ^ d := by ring
  calc ∑ β ∈ Finset.range (d + 1),
          ∑ _I ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun I ↦ I.card = β),
            ‖vecFourier e (finsetIndicator E) (0 : Fin d → F)‖ ^ 2 *
              ((Fintype.card F : ℝ) - 1) ^ β
      = ‖vecFourier e (finsetIndicator E) (0 : Fin d → F)‖ ^ 2 *
          ∑ β ∈ Finset.range (d + 1),
            ∑ _I ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun I ↦ I.card = β),
              ((Fintype.card F : ℝ) - 1) ^ β := by
        simp_rw [← Finset.mul_sum]
    _ = ((E.card : ℝ) ^ 2 / (Fintype.card F : ℝ) ^ (2 * d)) * (Fintype.card F : ℝ) ^ d := by
        rw [hzero, hbinom]
    _ = (E.card : ℝ) ^ 2 / (Fintype.card F : ℝ) ^ d := by
        have hq : (Fintype.card F : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
        rw [two_mul, pow_add]
        field_simp [hq]

private lemma sum_filter_card_eq_univ {d : ℕ} (g : Finset (Fin d) → ℝ) :
    ∑ β ∈ Finset.range (d + 1),
      ∑ I ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun I ↦ I.card = β), g I =
      ∑ I : Finset (Fin d), g I := by
  have huniv :
      (Finset.range (d + 1)).biUnion
          (fun β ↦ (Finset.univ : Finset (Finset (Fin d))).filter fun I ↦ I.card = β) =
        Finset.univ := by
    ext I
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    exact ⟨I.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ I), rfl⟩
  calc ∑ β ∈ Finset.range (d + 1),
        ∑ I ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun I ↦ I.card = β), g I
      = ∑ I ∈ (Finset.range (d + 1)).biUnion
            (fun β ↦ (Finset.univ : Finset (Finset (Fin d))).filter fun I ↦ I.card = β),
          g I := by
        rw [Finset.sum_biUnion]
        intro α _ β _ hαβ
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro I h1 h2
        rw [Finset.mem_filter] at h1 h2
        exact hαβ (h1.2.symm.trans h2.2)
    _ = ∑ I : Finset (Fin d), g I := by rw [huniv]

/-- Section 5 decomposition identity `bMain e d E = bM1 e d E + bM2 e d E + bM3 e d E`. -/
theorem bMain_eq_bM1_add_bM2_add_bM3 (e : AddChar F ℂ) (d : ℕ) (E : Finset (Fin d → F)) :
    bMain e d E = bM1 e d E + bM2 e d E + bM3 e d E := by
  have hsub (m : Fin d → F) :
      (∑ α ∈ Finset.range (d + 1),
          ∑ I ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun I ↦ I.card = d - α),
            ((Fintype.card F : ℝ) - 1) ^ zeroCountOn I m *
              (-1 : ℝ) ^ (d - α - zeroCountOn I m)) =
        ∑ I : Finset (Fin d),
          ((Fintype.card F : ℝ) - 1) ^ zeroCountOn I m *
            (-1 : ℝ) ^ (I.card - zeroCountOn I m) := by
    have hcongr :
        (∑ α ∈ Finset.range (d + 1),
            ∑ I ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun I ↦ I.card = d - α),
              ((Fintype.card F : ℝ) - 1) ^ zeroCountOn I m *
                (-1 : ℝ) ^ (d - α - zeroCountOn I m)) =
          ∑ α ∈ Finset.range (d + 1),
            ∑ I ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun I ↦ I.card = d - α),
              ((Fintype.card F : ℝ) - 1) ^ zeroCountOn I m *
                (-1 : ℝ) ^ (I.card - zeroCountOn I m) :=
      Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun I hI ↦ by
        rw [(Finset.mem_filter.mp hI).2]
    have huniv :
        (Finset.range (d + 1)).biUnion
            (fun α ↦ (Finset.univ : Finset (Finset (Fin d))).filter fun I ↦ I.card = d - α) =
          Finset.univ := by
      ext I
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]
      have hId : I.card ≤ d := by simpa using Finset.card_le_univ I
      exact ⟨d - I.card, by omega, by omega⟩
    rw [hcongr]
    calc ∑ α ∈ Finset.range (d + 1),
            ∑ I ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun I ↦ I.card = d - α),
              ((Fintype.card F : ℝ) - 1) ^ zeroCountOn I m *
                (-1 : ℝ) ^ (I.card - zeroCountOn I m)
        = ∑ I ∈ (Finset.range (d + 1)).biUnion
              (fun α ↦ (Finset.univ : Finset (Finset (Fin d))).filter fun I ↦ I.card = d - α),
            ((Fintype.card F : ℝ) - 1) ^ zeroCountOn I m *
              (-1 : ℝ) ^ (I.card - zeroCountOn I m) := by
          rw [Finset.sum_biUnion]
          intro α hα β hβ hαβ
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro I hIα hIβ
          rw [Finset.mem_filter] at hIα hIβ
          have hαle : α ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hα)
          have hβle : β ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hβ)
          exact hαβ (by omega)
      _ = ∑ I : Finset (Fin d),
            ((Fintype.card F : ℝ) - 1) ^ zeroCountOn I m *
              (-1 : ℝ) ^ (I.card - zeroCountOn I m) := by
          rw [huniv]
  have hmain_univ :
      bMain e d E =
        ∑ m : Fin d → F,
          ‖vecFourier e (finsetIndicator E) m‖ ^ 2 *
            ∑ I : Finset (Fin d),
              ((Fintype.card F : ℝ) - 1) ^ zeroCountOn I m *
                (-1 : ℝ) ^ (I.card - zeroCountOn I m) := by
    rw [bMain_def]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [hsub m]
  have hsplit_zero :
      (∑ m : Fin d → F,
          ‖vecFourier e (finsetIndicator E) m‖ ^ 2 *
            ∑ I : Finset (Fin d),
              ((Fintype.card F : ℝ) - 1) ^ zeroCountOn I m *
                (-1 : ℝ) ^ (I.card - zeroCountOn I m)) =
        (∑ m ∈ (Finset.univ : Finset (Fin d → F)).filter (fun m ↦ zeroCount m < d),
            ‖vecFourier e (finsetIndicator E) m‖ ^ 2 *
              ∑ I : Finset (Fin d),
                ((Fintype.card F : ℝ) - 1) ^ zeroCountOn I m *
                  (-1 : ℝ) ^ (I.card - zeroCountOn I m)) +
          bM3 e d E := by
    have hm0 :
        ‖vecFourier e (finsetIndicator E) (0 : Fin d → F)‖ ^ 2 *
            (∑ I : Finset (Fin d),
              ((Fintype.card F : ℝ) - 1) ^ zeroCountOn I (0 : Fin d → F) *
                (-1 : ℝ) ^ (I.card - zeroCountOn I (0 : Fin d → F))) =
          bM3 e d E := by
      rw [bM3_def, Finset.mul_sum]
      simp only [zeroCountOn_zero, Nat.sub_self, pow_zero, mul_one]
      have hcongr :
          (∑ β ∈ Finset.range (d + 1),
              ∑ I ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun I ↦ I.card = β),
                ‖vecFourier e (finsetIndicator E) (0 : Fin d → F)‖ ^ 2 *
                  ((Fintype.card F : ℝ) - 1) ^ β) =
            ∑ β ∈ Finset.range (d + 1),
              ∑ I ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun I ↦ I.card = β),
                ‖vecFourier e (finsetIndicator E) (0 : Fin d → F)‖ ^ 2 *
                  ((Fintype.card F : ℝ) - 1) ^ I.card :=
        Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun I hI ↦ by
          rw [(Finset.mem_filter.mp hI).2]
      rw [hcongr, sum_filter_card_eq_univ]
    rw [← hm0,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun m : Fin d → F ↦ zeroCount m < d)]
    congr 1
    have hnot :
        (Finset.univ : Finset (Fin d → F)).filter (fun m ↦ ¬zeroCount m < d) = {0} := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, not_lt]
      have hle := zeroCount_le m
      exact ⟨fun h ↦ zeroCount_eq_dim_iff.mp (by omega), fun h ↦ h ▸ by simp⟩
    rw [hnot, Finset.sum_singleton]
  have hm_ne_zero :
      (∑ m ∈ (Finset.univ : Finset (Fin d → F)).filter (fun m ↦ zeroCount m < d),
          ‖vecFourier e (finsetIndicator E) m‖ ^ 2 *
            ∑ I : Finset (Fin d),
              ((Fintype.card F : ℝ) - 1) ^ zeroCountOn I m *
                (-1 : ℝ) ^ (I.card - zeroCountOn I m)) =
        bM1 e d E + bM2 e d E := by
    rw [bM1_eq_zero, bM2_eq_zero, zero_add]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hlt : zeroCount m < d := (Finset.mem_filter.mp hm).2
    have hm_zero :
        (∑ I : Finset (Fin d),
            ((Fintype.card F : ℝ) - 1) ^ zeroCountOn I m *
              (-1 : ℝ) ^ (I.card - zeroCountOn I m)) = 0 := by
      let w := zeroCount m
      have heq_tot :
          (Finset.range (w + 1)).biUnion (fun β ↦
            (Finset.range (d - w + 1)).biUnion fun r ↦
              (Finset.univ : Finset (Finset (Fin d))).filter
                (fun I ↦ I.card = β + r ∧ zeroCountOn I m = β)) =
            Finset.univ := by
        ext I
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
          true_and, iff_true]
        have hβle : zeroCountOn I m ≤ w := by
          have hsub_idx :
              I.filter (fun i ↦ m i = 0) ⊆ Finset.univ.filter (fun i ↦ m i = 0) :=
            Finset.filter_subset_filter _ (Finset.subset_univ _)
          simpa [w, zeroCountOn_def, zeroCount_def] using Finset.card_le_card hsub_idx
        have hrle : I.card - zeroCountOn I m ≤ d - w := by
          have hsub_idx :
              I.filter (fun i ↦ ¬m i = 0) ⊆ Finset.univ.filter (fun i ↦ ¬m i = 0) :=
            Finset.filter_subset_filter _ (Finset.subset_univ _)
          have hc1 := Finset.card_filter_add_card_filter_not (s := I) (p := fun i ↦ m i = 0)
          have hc2 := Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Fin d))) (p := fun i ↦ m i = 0)
          have hle := Finset.card_le_card hsub_idx
          rw [← zeroCountOn_def] at hc1
          rw [← zeroCount_def, Finset.card_univ, Fintype.card_fin] at hc2
          have hzw : zeroCount m = w := rfl
          omega
        exact ⟨zeroCountOn I m, by omega, I.card - zeroCountOn I m, by omega,
          by have := zeroCountOn_le I m; omega, rfl⟩
      have hpart_I :
          (∑ I : Finset (Fin d),
              ((Fintype.card F : ℝ) - 1) ^ zeroCountOn I m *
                (-1 : ℝ) ^ (I.card - zeroCountOn I m)) =
            ∑ β ∈ Finset.range (w + 1),
              ((Fintype.card F : ℝ) - 1) ^ β *
                ∑ r ∈ Finset.range (d - w + 1),
                  ∑ _I ∈ (Finset.univ : Finset (Finset (Fin d))).filter
                      (fun I ↦ I.card = β + r ∧ zeroCountOn I m = β),
                    (-1 : ℝ) ^ r := by
        calc ∑ I : Finset (Fin d),
                ((Fintype.card F : ℝ) - 1) ^ zeroCountOn I m *
                  (-1 : ℝ) ^ (I.card - zeroCountOn I m)
            = ∑ I ∈ (Finset.range (w + 1)).biUnion (fun β ↦
                  (Finset.range (d - w + 1)).biUnion fun r ↦
                    (Finset.univ : Finset (Finset (Fin d))).filter
                      (fun I ↦ I.card = β + r ∧ zeroCountOn I m = β)),
                ((Fintype.card F : ℝ) - 1) ^ zeroCountOn I m *
                  (-1 : ℝ) ^ (I.card - zeroCountOn I m) := by rw [heq_tot]
          _ = ∑ β ∈ Finset.range (w + 1),
                ∑ r ∈ Finset.range (d - w + 1),
                  ∑ I ∈ (Finset.univ : Finset (Finset (Fin d))).filter
                      (fun I ↦ I.card = β + r ∧ zeroCountOn I m = β),
                    ((Fintype.card F : ℝ) - 1) ^ zeroCountOn I m *
                      (-1 : ℝ) ^ (I.card - zeroCountOn I m) := by
              rw [Finset.sum_biUnion]
              · refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_biUnion ?_
                intro r₁ _ r₂ _ hr
                dsimp only [Function.onFun]
                rw [Finset.disjoint_left]
                intro I h1 h2
                rw [Finset.mem_filter] at h1 h2
                exact hr (by omega)
              · intro β₁ _ β₂ _ hβ
                dsimp only [Function.onFun]
                rw [Finset.disjoint_left]
                intro I h1 h2
                rw [Finset.mem_biUnion] at h1 h2
                rcases h1 with ⟨r₁, _, h1⟩
                rcases h2 with ⟨r₂, _, h2⟩
                rw [Finset.mem_filter] at h1 h2
                exact hβ (h1.2.2.symm.trans h2.2.2)
          _ = ∑ β ∈ Finset.range (w + 1),
                ((Fintype.card F : ℝ) - 1) ^ β *
                  ∑ r ∈ Finset.range (d - w + 1),
                    ∑ _I ∈ (Finset.univ : Finset (Finset (Fin d))).filter
                        (fun I ↦ I.card = β + r ∧ zeroCountOn I m = β),
                      (-1 : ℝ) ^ r := by
              refine Finset.sum_congr rfl fun β _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun I hI ↦ ?_
              obtain ⟨_, hβ⟩ := (Finset.mem_filter.mp hI).2
              rw [hβ, show I.card - β = r by omega]
      rw [hpart_I]
      refine Finset.sum_eq_zero fun β _ ↦ ?_
      rw [sum_binom_zeroCountOn (m := m) (w := w) rfl hlt, mul_zero]
    rw [hm_zero, mul_zero]
  rw [hmain_univ, hsplit_zero, hm_ne_zero]

/-- Auxiliary tail estimate: `|bAux e d k E| ≤ 2 ^ d * |F| ^ (-k) * |E|`. -/
theorem abs_bAux_le {e : AddChar F ℂ} (he : e.IsPrimitive) {d k : ℕ} (hk : k ≤ d)
    (E : Finset (Fin d → F)) :
    |bAux e d k E| ≤ (2 : ℝ) ^ d * (Fintype.card F : ℝ) ^ (-(k : ℤ)) * (E.card : ℝ) := by
  rw [bAux_def, abs_neg]
  have hterm (m : Fin d → F) :
      |∑ α ∈ Finset.Ico k (d + 1),
          ∑ I ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun I ↦ I.card = d - α),
            ((Fintype.card F : ℝ) - 1) ^ zeroCountOn I m *
              (-1 : ℝ) ^ (d - α - zeroCountOn I m)| ≤
        (2 : ℝ) ^ d * (Fintype.card F : ℝ) ^ (d - k) := by
    have hqge1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos
    calc |∑ α ∈ Finset.Ico k (d + 1),
            ∑ I ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun I ↦ I.card = d - α),
              ((Fintype.card F : ℝ) - 1) ^ zeroCountOn I m *
                (-1 : ℝ) ^ (d - α - zeroCountOn I m)|
        ≤ ∑ α ∈ Finset.Ico k (d + 1),
            ∑ I ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun I ↦ I.card = d - α),
              |((Fintype.card F : ℝ) - 1) ^ zeroCountOn I m *
                (-1 : ℝ) ^ (d - α - zeroCountOn I m)| :=
          le_trans (Finset.abs_sum_le_sum_abs _ _)
            (Finset.sum_le_sum fun α _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ α ∈ Finset.Ico k (d + 1),
            ∑ _I ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun I ↦ I.card = d - α),
              (Fintype.card F : ℝ) ^ (d - k) := by
          refine Finset.sum_le_sum fun α hα ↦ Finset.sum_le_sum fun I hI ↦ ?_
          rw [abs_mul, abs_pow, abs_pow, abs_neg, abs_one, one_pow, mul_one,
            abs_of_nonneg (sub_nonneg.mpr hqge1)]
          have hkα : k ≤ α := (Finset.mem_Ico.mp hα).1
          have hIcard : I.card = d - α := (Finset.mem_filter.mp hI).2
          have hzle : zeroCountOn I m ≤ d - k := le_trans (zeroCountOn_le I m) (by omega)
          calc ((Fintype.card F : ℝ) - 1) ^ zeroCountOn I m
              ≤ (Fintype.card F : ℝ) ^ zeroCountOn I m :=
                pow_le_pow_left₀ (sub_nonneg.mpr hqge1) (by linarith) _
            _ ≤ (Fintype.card F : ℝ) ^ (d - k) :=
                pow_le_pow_right₀ hqge1 hzle
      _ ≤ (2 : ℝ) ^ d * (Fintype.card F : ℝ) ^ (d - k) := by
          have hcount :
              (∑ α ∈ Finset.Ico k (d + 1),
                  ∑ _I ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun I ↦ I.card = d - α),
                    (Fintype.card F : ℝ) ^ (d - k)) =
                (∑ α ∈ Finset.Ico k (d + 1), (d.choose (d - α) : ℝ)) *
                  (Fintype.card F : ℝ) ^ (d - k) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun α _ ↦ ?_
            have hcard :
                ((Finset.univ : Finset (Finset (Fin d))).filter (fun I ↦ I.card = d - α)).card =
                  d.choose (d - α) := by
              simp [Fintype.card_fin]
            rw [Finset.sum_const, nsmul_eq_mul, hcard]
          rw [hcount]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hsum_ch :
              ∑ α ∈ Finset.Ico k (d + 1), (d.choose (d - α) : ℝ) ≤
                ∑ α ∈ Finset.range (d + 1), (d.choose α : ℝ) := by
            have hsub : Finset.Ico k (d + 1) ⊆ Finset.range (d + 1) := by
              intro α hα
              exact Finset.mem_range.mpr (Finset.mem_Ico.mp hα).2
            calc ∑ α ∈ Finset.Ico k (d + 1), (d.choose (d - α) : ℝ)
                = ∑ α ∈ Finset.Ico k (d + 1), (d.choose α : ℝ) :=
                  Finset.sum_congr rfl fun α hα ↦ by
                    have hαd : α ≤ d := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hα).2
                    rw [Nat.choose_symm hαd]
              _ ≤ ∑ α ∈ Finset.range (d + 1), (d.choose α : ℝ) :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
          have h2d : ∑ α ∈ Finset.range (d + 1), (d.choose α : ℝ) = (2 : ℝ) ^ d := by
            have hnat : ∑ α ∈ Finset.range (d + 1), d.choose α = 2 ^ d := Nat.sum_range_choose d
            exact_mod_cast hnat
          exact hsum_ch.trans_eq h2d
  calc |∑ m : Fin d → F,
          ‖vecFourier e (finsetIndicator E) m‖ ^ 2 *
            ∑ α ∈ Finset.Ico k (d + 1),
              ∑ I ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun I ↦ I.card = d - α),
                ((Fintype.card F : ℝ) - 1) ^ zeroCountOn I m *
                  (-1 : ℝ) ^ (d - α - zeroCountOn I m)|
      ≤ ∑ m : Fin d → F,
          ‖vecFourier e (finsetIndicator E) m‖ ^ 2 *
            |∑ α ∈ Finset.Ico k (d + 1),
              ∑ I ∈ (Finset.univ : Finset (Finset (Fin d))).filter (fun I ↦ I.card = d - α),
                ((Fintype.card F : ℝ) - 1) ^ zeroCountOn I m *
                  (-1 : ℝ) ^ (d - α - zeroCountOn I m)| := by
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun m _ ↦ ?_)
        rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    _ ≤ ∑ m : Fin d → F,
          ‖vecFourier e (finsetIndicator E) m‖ ^ 2 *
            ((2 : ℝ) ^ d * (Fintype.card F : ℝ) ^ (d - k)) :=
        Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left (hterm m) (sq_nonneg _)
    _ = ((2 : ℝ) ^ d * (Fintype.card F : ℝ) ^ (d - k)) *
          ∑ m : Fin d → F, ‖vecFourier e (finsetIndicator E) m‖ ^ 2 := by
        rw [← Finset.sum_mul, mul_comm]
    _ = ((2 : ℝ) ^ d * (Fintype.card F : ℝ) ^ (d - k)) *
          ((E.card : ℝ) / (Fintype.card F : ℝ) ^ d) := by
        rw [plancherel_finsetIndicator he E]
    _ = (2 : ℝ) ^ d * (Fintype.card F : ℝ) ^ (-(k : ℤ)) * (E.card : ℝ) := by
        have hq : (Fintype.card F : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
        have hsplit : (Fintype.card F : ℝ) ^ d = (Fintype.card F : ℝ) ^ (d - k) *
            (Fintype.card F : ℝ) ^ k := by
          rw [← pow_add, Nat.sub_add_cancel hk]
        rw [hsplit, zpow_neg, zpow_natCast]
        field_simp [hq]

/-- Section 5 lower bound for the $B$-term sum (`k ≤ d`):
`∑ m, ‖vecFourier e 1_E m‖ ^ 2 * sphereTermBReal d k m ≥ |E| ^ 2 / |F| ^ d -`
`2 ^ d * |F| ^ (-k) * |E|`. -/
theorem sum_normSq_vecFourier_mul_sphereTermB_ge_section5 {e : AddChar F ℂ} (he : e.IsPrimitive)
    {d k : ℕ} (hk : k ≤ d) (E : Finset (Fin d → F)) :
    (E.card : ℝ) ^ 2 / (Fintype.card F : ℝ) ^ d -
        (2 : ℝ) ^ d * (Fintype.card F : ℝ) ^ (-(k : ℤ)) * (E.card : ℝ) ≤
      ∑ m : Fin d → F, ‖vecFourier e (finsetIndicator E) m‖ ^ 2 * sphereTermBReal d k m := by
  rw [sum_normSq_vecFourier_mul_sphereTermB_eq_bMain_add_bAux e hk E,
    bMain_eq_bM1_add_bM2_add_bM3, bM1_eq_zero, bM2_eq_zero, bM3_eq, zero_add, zero_add]
  have haux := abs_bAux_le he hk E
  linarith [(abs_le.mp haux).1]

end Section5Decomposition

end Papers.arxiv_2601_00529

end
