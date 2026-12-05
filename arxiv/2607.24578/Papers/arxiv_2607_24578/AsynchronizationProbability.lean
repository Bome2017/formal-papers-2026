module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Abedi, Ahmed Badawy, Amr Mohamed,
   "Communication Security via Temporal Dependency", arXiv:2607.24578,
   https://arxiv.org/abs/2607.24578. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2607.24578/README.md.
-/

public import Papers.arxiv_2607_24578.BlockProbabilitySpace

/-!
# Finite-Horizon Block Asynchronization Factorization (Theorem 2 & Appendix D)

Formalizes the complete Appendix D joint block asynchronization derivation for Section IV,
Theorem 2 (`\label{Lemma:P_async}`, `\label{eq:theorem_Pasy_exact_G}`,
`\label{eq:theorem_Pasy_cond_exact_G}`) of Mohsen Abedi, Ahmed Badawy, and Amr Mohamed,
*Communication Security via Temporal Dependency* (`arXiv:2607.24578v1`), proved under standard
Lean axioms on top of `Papers.arxiv-2607.24578.BlockProbabilitySpace`.

## Main declarations

* `blockProb_bobDecodeEvent_and_notMem_eveRowSpace`,
  `blockProb_bobDecodeEvent_and_notMem_eveRowSpace_of_hammingNorm`: exact joint block
  asynchronization factorization
  $\mathbb{P}(\mathcal{E}_{\mathrm{B}}(T, M) \cap \{s \notin \mathrm{row}(A_{\mathrm{E}})\}) =
  f_{\mathrm{B}, M}^{\mathrm{exact}}(T, M) \cdot P_{\mathrm{asy}\mid T', T, M}$ for every nonzero
  state $s \in \mathbb{F}_2^N \setminus \{0\}$ and every weight-$D$ state ($D \ge 1$).
* `condProb_notMem_eveRowSpace_eq_condAsyncProb`: exact conditional asynchronization ratio
  $\mathbb{P}(\mathcal{E}_{\mathrm{B}}(T, M) \cap \{s \notin \mathrm{row}(A_{\mathrm{E}})\}) /
  \mathbb{P}(\mathcal{E}_{\mathrm{B}}(T, M)) = P_{\mathrm{asy}\mid T', T, M}$ for
  $P_{\mathrm{B}} \in (0, 1)$.
* `bobDecodeEvent_eq_of_and`, `blockProb_exists_bobDecodeEvent_and_notMem_eveRowSpace`:
  pairwise disjointness of Bob's exact $(T, M)$ decoding events across $T \in [N, T']$,
  $M \in [N, T]$, and exact finite-horizon sum
  $\mathbb{P}(\bigcup_{T, M} \mathcal{E}_{\mathrm{B}}(T, M) \cap
  \{s \notin \mathrm{row}(A_{\mathrm{E}})\}) = \sum_{T=N}^{T'}\sum_{M=N}^{T}
  f_{\mathrm{B}, M}^{\mathrm{exact}}(T, M) P_{\mathrm{asy}\mid T', T, M}$.

## Source correspondence

* Section IV, Theorem 2 (`\label{Lemma:P_async}`, `\label{eq:theorem_Pasy_exact_G}`,
  `\label{eq:theorem_Pasy_cond_exact_G}`) & Appendix D (`\label{appendix:P_asy}`,
  `\label{eq:Pasy_exact_G}`–`\label{eq:s_not_row_G}`):
  `blockProb_bobDecodeEvent_and_notMem_eveRowSpace`,
  `blockProb_bobDecodeEvent_and_notMem_eveRowSpace_of_hammingNorm`,
  `condProb_notMem_eveRowSpace_eq_condAsyncProb`,
  `blockProb_exists_bobDecodeEvent_and_notMem_eveRowSpace`.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_24578

open Finset Function Matrix
open scoped BigOperators

/-! ### Exact Block Asynchronization Derivation (Appendix D) -/

section ExactAsynchronizationDerivation

private lemma finrank_span_insert_of_notMem {N : ℕ} {U : Set (Fin N → ZMod 2)}
    {v : Fin N → ZMod 2} (hv : v ∉ Submodule.span (ZMod 2) U) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (insert v U)) =
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) U) + 1 := by
  let W := Submodule.span (ZMod 2) U
  let L := Submodule.span (ZMod 2) ({v} : Set (Fin N → ZMod 2))
  have hv0 : v ≠ 0 := fun h0 ↦ hv (h0 ▸ Submodule.zero_mem W)
  have hL : Module.finrank (ZMod 2) L = 1 := finrank_span_singleton hv0
  have hinf : L ⊓ W = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rcases Submodule.mem_span_singleton.mp hx.1 with ⟨c, rfl⟩
    fin_cases c
    · change (0 : ZMod 2) • v ∈ (⊥ : Submodule (ZMod 2) (Fin N → ZMod 2))
      rw [zero_smul]
      exact Submodule.zero_mem _
    · have h1 : (1 : ZMod 2) • v ∈ W := hx.2
      rw [one_smul] at h1
      exact False.elim (hv h1)
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq L W
  rw [hinf, finrank_bot, add_zero, hL] at hsup
  change Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (insert v U)) =
    Module.finrank (ZMod 2) W + 1
  rw [Submodule.span_insert, hsup, add_comm]

private lemma rank_submatrix_union_eq_fromRows {N T' : ℕ} (S₁ S₂ : Finset (Fin T'))
    (A : Matrix (Fin T') (Fin N) (ZMod 2)) :
    (A.submatrix (fun i : (S₁ ∪ S₂ : Finset (Fin T')) ↦ (i : Fin T')) id).rank =
      (Matrix.fromRows (A.submatrix (fun i : S₁ ↦ (i : Fin T')) id)
        (A.submatrix (fun i : S₂ ↦ (i : Fin T')) id)).rank := by
  rw [rank_submatrix_finset_eq_finrank_span, ← Matrix.finrank_range_vecMulLinear,
    Matrix.range_vecMulLinear_fromRows, range_submatrix_finset_eq_span,
    range_submatrix_finset_eq_span, Finset.coe_union, Set.image_union, Submodule.span_union]

private def shearEquivZModTwo {N : ℕ} (i₀ : Fin N) (v : Fin N → ZMod 2) :
    (Fin N → ZMod 2) ≃ₗ[ZMod 2] (Fin N → ZMod 2) where
  toFun x j := if j = i₀ then x i₀ else x j + x i₀ * v j
  map_add' x y := by ext j; by_cases hj : j = i₀ <;> simp [hj]; ring
  map_smul' c x := by ext j; by_cases hj : j = i₀ <;> simp [hj]; ring
  invFun x j := if j = i₀ then x i₀ else x j + x i₀ * v j
  left_inv x := by
    ext j; by_cases hj : j = i₀
    · simp [hj]
    · simp only [hj, ↓reduceIte, add_assoc]
      have h2 : ∀ z : ZMod 2, z + z = 0 := fun z ↦ by fin_cases z <;> decide
      rw [h2, add_zero]
  right_inv x := by
    ext j; by_cases hj : j = i₀
    · simp [hj]
    · simp only [hj, ↓reduceIte, add_assoc]
      have h2 : ∀ z : ZMod 2, z + z = 0 := fun z ↦ by fin_cases z <;> decide
      rw [h2, add_zero]

private lemma exists_linearEquiv_zmod_two {N : ℕ} {v w : Fin N → ZMod 2}
    (hv : v ≠ 0) (hw : w ≠ 0) :
    ∃ g : (Fin N → ZMod 2) ≃ₗ[ZMod 2] (Fin N → ZMod 2), g v = w := by
  have hex : ∀ {u : Fin N → ZMod 2}, u ≠ 0 → ∃ i : Fin N, u i = 1 := fun {u} hu ↦ by
    by_contra! hall
    apply hu; ext i
    have hi := hall i
    generalize hui : u i = x
    fin_cases x
    · rfl
    · exact False.elim (hi hui)
  obtain ⟨iv, hiv⟩ := hex hv
  obtain ⟨iw, hiw⟩ := hex hw
  let ev := shearEquivZModTwo iv v
  let ew := shearEquivZModTwo iw w
  let ep : (Fin N → ZMod 2) ≃ₗ[ZMod 2] (Fin N → ZMod 2) :=
    LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (Equiv.swap iv iw)
  have hev : ev (Pi.single iv 1) = v := by
    ext j; by_cases hj : j = iv
    · subst hj; simp [ev, shearEquivZModTwo, hiv]
    · simp [ev, shearEquivZModTwo, hj]
  have hew : ew (Pi.single iw 1) = w := by
    ext j; by_cases hj : j = iw
    · subst hj; simp [ew, shearEquivZModTwo, hiw]
    · simp [ew, shearEquivZModTwo, hj]
  have hep : ep (Pi.single iv 1) = Pi.single iw 1 := by
    ext j; simp only [ep, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply]
    by_cases hj : j = iw
    · subst hj; simp
    · by_cases hjv : j = iv
      · subst hjv; simp [Equiv.swap_apply_left, Pi.single_eq_of_ne hj,
          Pi.single_eq_of_ne (Ne.symm hj)]
      · simp [Equiv.swap_apply_of_ne_of_ne hjv hj, Pi.single_eq_of_ne hjv, Pi.single_eq_of_ne hj]
  refine ⟨(ev.symm.trans ep).trans ew, ?_⟩
  have hev' : ev.symm v = Pi.single iv 1 := ev.symm_apply_eq.mpr hev.symm
  simp [hev', hep, hew]

private lemma span_image_mapRow {N T' : ℕ}
    (g : (Fin N → ZMod 2) ≃ₗ[ZMod 2] (Fin N → ZMod 2))
    (A : Matrix (Fin T') (Fin N) (ZMod 2)) (S : Finset (Fin T')) :
    Submodule.span (ZMod 2) ((Matrix.of fun i ↦ g (A i)).row '' (S : Set (Fin T'))) =
      Submodule.map g.toLinearMap (Submodule.span (ZMod 2) (A.row '' (S : Set (Fin T')))) := by
  have himg : (Matrix.of fun i ↦ g (A i)).row '' (S : Set (Fin T')) =
      g.toLinearMap '' (A.row '' (S : Set (Fin T'))) := by
    ext x
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨A.row i, ⟨i, hi, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      exact ⟨i, hi, rfl⟩
  rw [himg, LinearMap.map_span]

private lemma natCard_notMem_span_eq {N T' : ℕ}
    (P : Matrix (Fin T') (Fin N) (ZMod 2) → Prop)
    (hP : ∀ (g : (Fin N → ZMod 2) ≃ₗ[ZMod 2] (Fin N → ZMod 2))
      (A : Matrix (Fin T') (Fin N) (ZMod 2)), P (Matrix.of fun i ↦ g (A i)) ↔ P A)
    (E : Finset (Fin T')) (r' : ℕ) {s : Fin N → ZMod 2} (hs : s ≠ 0) :
    (2 ^ N - 1) *
        Nat.card {A : Matrix (Fin T') (Fin N) (ZMod 2) //
          P A ∧ (A.submatrix (fun i : E ↦ (i : Fin T')) id).rank = r' ∧
            s ∉ Submodule.span (ZMod 2) (A.row '' (E : Set (Fin T')))} =
      (2 ^ N - 2 ^ r') *
        Nat.card {A : Matrix (Fin T') (Fin N) (ZMod 2) //
          P A ∧ (A.submatrix (fun i : E ↦ (i : Fin T')) id).rank = r'} := by
  classical
  have hvec_card : Fintype.card (Fin N → ZMod 2) = 2 ^ N := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hcongr : ∀ {w : Fin N → ZMod 2}, w ≠ 0 →
      Nat.card {A : Matrix (Fin T') (Fin N) (ZMod 2) //
          P A ∧ (A.submatrix (fun i : E ↦ (i : Fin T')) id).rank = r' ∧
            w ∉ Submodule.span (ZMod 2) (A.row '' (E : Set (Fin T')))} =
        Nat.card {A : Matrix (Fin T') (Fin N) (ZMod 2) //
          P A ∧ (A.submatrix (fun i : E ↦ (i : Fin T')) id).rank = r' ∧
            s ∉ Submodule.span (ZMod 2) (A.row '' (E : Set (Fin T')))} := by
    intro w hw
    obtain ⟨g, hgs⟩ := exists_linearEquiv_zmod_two hs hw
    symm
    refine Nat.card_congr
      { toFun := fun A ↦ ⟨Matrix.of fun i ↦ g (A.1 i), (hP g A.1).mpr A.2.1, ?_, ?_⟩
        invFun := fun B ↦ ⟨Matrix.of fun i ↦ g.symm (B.1 i), ?_⟩
        left_inv := fun A ↦ by ext i j; change g.symm (g (A.1 i)) j = A.1 i j; simp
        right_inv := fun B ↦ by ext i j; change g (g.symm (B.1 i)) j = B.1 i j; simp }
    · rw [rank_submatrix_finset_eq_finrank_span, span_image_mapRow, g.finrank_map_eq,
        ← rank_submatrix_finset_eq_finrank_span]
      exact A.2.2.1
    · rw [← hgs, span_image_mapRow]
      intro hmem
      rcases Submodule.mem_map.mp hmem with ⟨u, hu, hgu⟩
      exact A.2.2.2 (g.injective hgu ▸ hu)
    · rcases B with ⟨Bmat, hBP, hBr, hBw⟩
      have hcancel : (Matrix.of fun i ↦ g ((Matrix.of fun k ↦ g.symm (Bmat k)) i)) = Bmat := by
        ext i j; change g (g.symm (Bmat i)) j = Bmat i j; simp
      refine ⟨(hP g _).mp (hcancel.symm ▸ hBP), ?_, ?_⟩
      · rw [← hcancel, rank_submatrix_finset_eq_finrank_span, span_image_mapRow,
          g.finrank_map_eq, ← rank_submatrix_finset_eq_finrank_span] at hBr
        exact hBr
      · intro hsA
        apply hBw
        rw [← hcancel, ← hgs, span_image_mapRow]
        exact Submodule.mem_map_of_mem hsA
  let S₁ := (w : {w : Fin N → ZMod 2 // w ≠ 0}) ×
    {A : Matrix (Fin T') (Fin N) (ZMod 2) //
      P A ∧ (A.submatrix (fun i : E ↦ (i : Fin T')) id).rank = r' ∧
        w.1 ∉ Submodule.span (ZMod 2) (A.row '' (E : Set (Fin T')))}
  let S₂ := (A : {A : Matrix (Fin T') (Fin N) (ZMod 2) //
      P A ∧ (A.submatrix (fun i : E ↦ (i : Fin T')) id).rank = r'}) ×
    {w : Fin N → ZMod 2 //
      w ≠ 0 ∧ w ∉ Submodule.span (ZMod 2) (A.1.row '' (E : Set (Fin T')))}
  let bij : S₁ ≃ S₂ :=
    { toFun := fun p ↦ ⟨⟨p.2.1, p.2.2.1, p.2.2.2.1⟩, ⟨p.1.1, p.1.2, p.2.2.2.2⟩⟩
      invFun := fun q ↦ ⟨⟨q.2.1, q.2.2.1⟩, ⟨q.1.1, q.1.2.1, q.1.2.2, q.2.2.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hnz_card : Fintype.card {w : Fin N → ZMod 2 // w ≠ 0} = 2 ^ N - 1 := by
    rw [Fintype.card_subtype_compl (· = (0 : Fin N → ZMod 2)), Fintype.card_subtype_eq, hvec_card]
  have h1 : Fintype.card S₁ =
      (2 ^ N - 1) * Nat.card {A : Matrix (Fin T') (Fin N) (ZMod 2) //
        P A ∧ (A.submatrix (fun i : E ↦ (i : Fin T')) id).rank = r' ∧
          s ∉ Submodule.span (ZMod 2) (A.row '' (E : Set (Fin T')))} := by
    rw [Fintype.card_sigma]
    have hconst :
        (∑ w : {w : Fin N → ZMod 2 // w ≠ 0},
            Fintype.card {A : Matrix (Fin T') (Fin N) (ZMod 2) //
              P A ∧ (A.submatrix (fun i : E ↦ (i : Fin T')) id).rank = r' ∧
                w.1 ∉ Submodule.span (ZMod 2) (A.row '' (E : Set (Fin T')))}) =
          ∑ _w : {w : Fin N → ZMod 2 // w ≠ 0},
            Nat.card {A : Matrix (Fin T') (Fin N) (ZMod 2) //
              P A ∧ (A.submatrix (fun i : E ↦ (i : Fin T')) id).rank = r' ∧
                s ∉ Submodule.span (ZMod 2) (A.row '' (E : Set (Fin T')))} := by
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [← Nat.card_eq_fintype_card, hcongr w.2]
    rw [hconst, Finset.sum_const, Finset.card_univ, hnz_card, smul_eq_mul]
  have h2 : Fintype.card S₂ =
      (2 ^ N - 2 ^ r') * Nat.card {A : Matrix (Fin T') (Fin N) (ZMod 2) //
        P A ∧ (A.submatrix (fun i : E ↦ (i : Fin T')) id).rank = r'} := by
    rw [Fintype.card_sigma]
    have hconst :
        (∑ A : {A : Matrix (Fin T') (Fin N) (ZMod 2) //
            P A ∧ (A.submatrix (fun i : E ↦ (i : Fin T')) id).rank = r'},
          Fintype.card {w : Fin N → ZMod 2 //
            w ≠ 0 ∧ w ∉ Submodule.span (ZMod 2) (A.1.row '' (E : Set (Fin T')))}) =
          ∑ _A : {A : Matrix (Fin T') (Fin N) (ZMod 2) //
              P A ∧ (A.submatrix (fun i : E ↦ (i : Fin T')) id).rank = r'},
            (2 ^ N - 2 ^ r') := by
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      let U := Submodule.span (ZMod 2) (A.1.row '' (E : Set (Fin T')))
      have hfinU : Module.finrank (ZMod 2) U = r' := by
        rw [← rank_submatrix_finset_eq_finrank_span]
        exact A.2.2
      have hU_card : Fintype.card U = 2 ^ r' := by
        rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := U), ZMod.card, hfinU]
      have heq_sub : {w : Fin N → ZMod 2 // w ≠ 0 ∧ w ∉ U} ≃ {w : Fin N → ZMod 2 // w ∉ U} :=
        { toFun := fun w ↦ ⟨w.1, w.2.2⟩
          invFun := fun w ↦ ⟨w.1, fun h0 ↦ w.2 (h0 ▸ Submodule.zero_mem U), w.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [Fintype.card_congr heq_sub, Fintype.card_subtype_compl (· ∈ U), hvec_card]
      have hU_eq : Fintype.card {w : Fin N → ZMod 2 // w ∈ U} = Fintype.card U := rfl
      rw [hU_eq, hU_card]
    rw [hconst, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
      mul_comm]
  rw [← h1, ← h2]
  exact Fintype.card_congr bij

private lemma rank_submatrix_mono {N T' : ℕ} {S₁ S₂ : Finset (Fin T')} (hsub : S₁ ⊆ S₂)
    (A : Matrix (Fin T') (Fin N) (ZMod 2)) :
    (A.submatrix (fun i : S₁ ↦ (i : Fin T')) id).rank ≤
      (A.submatrix (fun i : S₂ ↦ (i : Fin T')) id).rank := by
  rw [rank_submatrix_finset_eq_finrank_span, rank_submatrix_finset_eq_finrank_span]
  exact Submodule.finrank_mono (Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr hsub)))

private lemma rank_submatrix_le_sub_one_of_notMem {N T' : ℕ} (hN : 1 ≤ N)
    {E : Finset (Fin T')} {A : Matrix (Fin T') (Fin N) (ZMod 2)} {s : Fin N → ZMod 2}
    (hs : s ∉ Submodule.span (ZMod 2) (A.row '' (E : Set (Fin T')))) :
    (A.submatrix (fun i : E ↦ (i : Fin T')) id).rank ≤ N - 1 := by
  rw [rank_submatrix_finset_eq_finrank_span]
  have hne : Submodule.span (ZMod 2) (A.row '' (E : Set (Fin T'))) ≠ ⊤ := fun htop ↦
    hs (htop.symm ▸ Submodule.mem_top)
  have hlt := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hne)
  rw [finrank_top, Module.finrank_fin_fun] at hlt
  omega

private lemma rank_submatrix_mapRow {N T' : ℕ}
    (g : (Fin N → ZMod 2) ≃ₗ[ZMod 2] (Fin N → ZMod 2))
    (A : Matrix (Fin T') (Fin N) (ZMod 2)) (S : Finset (Fin T')) :
    ((Matrix.of fun i ↦ g (A i)).submatrix (fun i : S ↦ (i : Fin T')) id).rank =
      (A.submatrix (fun i : S ↦ (i : Fin T')) id).rank := by
  rw [rank_submatrix_finset_eq_finrank_span, span_image_mapRow, g.finrank_map_eq,
    ← rank_submatrix_finset_eq_finrank_span]

private lemma bobDecodeEvent_mapRow_iff {N T' : ℕ} (T M : ℕ)
    (g : (Fin N → ZMod 2) ≃ₗ[ZMod 2] (Fin N → ZMod 2))
    (ξB : Fin T' → Bool) (A : Matrix (Fin T') (Fin N) (ZMod 2)) :
    bobDecodeEvent T M ξB (Matrix.of fun i ↦ g (A i)) ↔ bobDecodeEvent T M ξB A := by
  rw [bobDecodeEvent_def, bobDecodeEvent_def]
  split_ifs with hT
  · rw [rank_submatrix_mapRow, bobRowSpace_def, bobRowSpace_def,
      range_submatrix_finset_eq_span, range_submatrix_finset_eq_span, span_image_mapRow]
    have hmem : (Matrix.of fun i ↦ g (A i)) ⟨T - 1, by omega⟩ ∈
        Submodule.map g.toLinearMap
          (Submodule.span (ZMod 2) (A.row '' (bobSlotSet ξB (T - 1) : Set (Fin T')))) ↔
        A ⟨T - 1, by omega⟩ ∈
          Submodule.span (ZMod 2) (A.row '' (bobSlotSet ξB (T - 1) : Set (Fin T'))) := by
      change g (A ⟨T - 1, by omega⟩) ∈ _ ↔ _
      exact ⟨fun ⟨u, hu, hgu⟩ ↦ g.injective hgu ▸ hu, fun hu ↦ Submodule.mem_map_of_mem hu⟩
    rw [hmem]
  · rfl

private lemma rank_submatrix_congr_finset {N T' : ℕ} {S₁ S₂ : Finset (Fin T')} (h : S₁ = S₂)
    (A : Matrix (Fin T') (Fin N) (ZMod 2)) :
    (A.submatrix (fun i : S₁ ↦ (i : Fin T')) id).rank =
      (A.submatrix (fun i : S₂ ↦ (i : Fin T')) id).rank := by
  subst h; rfl

private lemma sharedSubmatrix_rank_eq {N T T' M : ℕ} (hN : 1 ≤ N) (hNT : N ≤ T) (hTT' : T ≤ T')
    {ξB : Fin T' → Bool} {A : Matrix (Fin T') (Fin N) (ZMod 2)}
    (hdec : bobDecodeEvent T M ξB A) {E_pre : Finset (Fin T')}
    (hEpre : E_pre ⊆ bobSlotSet ξB (T - 1)) {z : ℕ} (hz : z < 2) {rPre : ℕ}
    (hrPre : (A.submatrix (fun i : E_pre ↦ (i : Fin T')) id).rank = rPre) :
    (A.submatrix
        (fun i : ((if z = 1 then insert (⟨T - 1, by omega⟩ : Fin T') E_pre else E_pre) :
          Finset (Fin T')) ↦ (i : Fin T')) id).rank =
      rPre + z := by
  have hT1 : 1 ≤ T := le_trans hN hNT
  let t₀ : Fin T' := ⟨T - 1, by omega⟩
  rw [bobDecodeEvent_def, dite_eq_left_of_eq_true (eq_true ⟨hT1, hTT'⟩)] at hdec
  interval_cases z
  · rw [rank_submatrix_congr_finset (ite_eq_right (by decide)), hrPre, add_zero]
  · have ht₀_not : A t₀ ∉ Submodule.span (ZMod 2) (A.row '' (E_pre : Set (Fin T'))) := by
      intro hmem
      apply hdec.2.2.2
      rw [bobRowSpace_def, range_submatrix_finset_eq_span]
      exact Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr hEpre)) hmem
    rw [rank_submatrix_congr_finset (ite_eq_left rfl), rank_submatrix_finset_eq_finrank_span,
      Finset.coe_insert, Set.image_insert_eq]
    change Module.finrank (ZMod 2)
      (Submodule.span (ZMod 2) (insert (A t₀) (A.row '' (E_pre : Set (Fin T'))))) = rPre + 1
    rw [finrank_span_insert_of_notMem ht₀_not, ← rank_submatrix_finset_eq_finrank_span, hrPre]

private lemma cast_natCard_bobDecode_submatrix_ranks {N T T' M : ℕ}
    (hN : 1 ≤ N) (hNT : N ≤ T) (hTT' : T ≤ T') (hM : M ∈ Finset.Icc N T)
    {ξB : Fin T' → Bool} (hcard : (bobSlotSet ξB (T - 1)).card = M - 1)
    (ht₀ : ξB ⟨T - 1, by omega⟩ = true)
    {E_pre E_extra : Finset (Fin T')}
    (hEpre : E_pre ⊆ bobSlotSet ξB (T - 1))
    (hEextra : E_extra ⊆ Finset.univ \ insert ⟨T - 1, by omega⟩ (bobSlotSet ξB (T - 1)))
    {z : ℕ} (hz : z < 2) (rPre : ℕ) {r' : ℕ} (hr'1 : rPre + z ≤ r') (hr'2 : r' ≤ N - 1) :
    (Nat.card { A : Matrix (Fin T') (Fin N) (ZMod 2) //
        bobDecodeEvent T M ξB A ∧
          (A.submatrix (fun i : E_pre ↦ (i : Fin T')) id).rank = rPre ∧
          (A.submatrix (fun i :
            ((if z = 1 then insert (⟨T - 1, by omega⟩ : Fin T') E_pre else E_pre) ∪ E_extra :
              Finset (Fin T')) ↦ (i : Fin T')) id).rank = r' } : ℝ) *
        ((2 : ℝ) ^ (T' * N))⁻¹ =
      (rankProbPsi (M - 1) N (N - 1) / 2) *
        submatrixRankTheta (M - 1) N (N - 1) E_pre.card rPre *
        rankProbPsi E_extra.card (N - (rPre + z)) (r' - (rPre + z)) := by
  classical
  have hNM : N ≤ M := (Finset.mem_Icc.mp hM).1
  have hMT : M ≤ T := (Finset.mem_Icc.mp hM).2
  have hT1 : 1 ≤ T := le_trans hN hNT
  let t₀ : Fin T' := ⟨T - 1, by omega⟩
  let B_slots : Finset (Fin T') := bobSlotSet ξB (T - 1)
  have ht₀B : t₀ ∉ B_slots := by simp [B_slots, t₀]
  let S_extra : Finset (Fin T') := Finset.univ \ insert t₀ B_slots
  let R_unused : Finset (Fin T') := S_extra \ E_extra
  let E_shared : Finset (Fin T') := if z = 1 then insert t₀ E_pre else E_pre
  let E_all : Finset (Fin T') := E_shared ∪ E_extra
  have hEshared_sub : E_shared ⊆ insert t₀ B_slots := by
    by_cases hz1 : z = 1
    · simp only [E_shared, hz1, ↓reduceIte]
      exact Finset.insert_subset_insert t₀ hEpre
    · simp only [E_shared, hz1, ↓reduceIte]
      exact hEpre.trans (Finset.subset_insert t₀ B_slots)
  have hEextra_not_B : ∀ {j : Fin T'}, j ∈ E_extra → j ∉ B_slots ∧ j ≠ t₀ := fun hj ↦ by
    have hs := Finset.mem_sdiff.mp (hEextra hj)
    simp only [Finset.mem_insert, not_or] at hs
    exact ⟨hs.2.2, hs.2.1⟩
  have hR_not : ∀ {k : Fin T'}, k ∈ R_unused → k ∉ B_slots ∧ k ≠ t₀ ∧ k ∉ E_extra :=
    fun hk ↦ by
      have hk' := Finset.mem_sdiff.mp hk
      have hs := Finset.mem_sdiff.mp hk'.1
      simp only [Finset.mem_insert, not_or] at hs
      exact ⟨hs.2.2, hs.2.1, hk'.2⟩
  let eFour : (B_slots ⊕ Unit) ⊕ (E_extra ⊕ R_unused) ≃ Fin T' :=
    { toFun := fun x ↦ match x with
        | Sum.inl (Sum.inl i) => i.1
        | Sum.inl (Sum.inr ()) => t₀
        | Sum.inr (Sum.inl j) => j.1
        | Sum.inr (Sum.inr k) => k.1
      invFun := fun r ↦
        if hrB : r ∈ B_slots then Sum.inl (Sum.inl ⟨r, hrB⟩)
        else if hrt : r = t₀ then Sum.inl (Sum.inr ())
        else if hrE : r ∈ E_extra then Sum.inr (Sum.inl ⟨r, hrE⟩)
        else Sum.inr (Sum.inr ⟨r, Finset.mem_sdiff.mpr
          ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, by simp [hrB, hrt]⟩, hrE⟩⟩)
      left_inv := fun x ↦ by
        rcases x with (i | ⟨⟩) | (j | k)
        · simp [i.2]
        · simp [ht₀B]
        · have hj := hEextra_not_B j.2
          simp [hj.1, hj.2, j.2]
        · have hk := hR_not k.2
          simp [hk.1, hk.2.1, hk.2.2]
      right_inv := fun r ↦ by
        by_cases hrB : r ∈ B_slots
        · simp [hrB]
        · by_cases hrt : r = t₀
          · subst hrt; simp [hrB]
          · by_cases hrE : r ∈ E_extra
            · simp [hrB, hrt, hrE]
            · simp [hrB, hrt, hrE] }
  let E_pre_in_B : Finset B_slots := Finset.univ.filter fun i : B_slots ↦ i.1 ∈ E_pre
  let ePre : E_pre_in_B ≃ E_pre :=
    { toFun := fun i ↦ ⟨i.1.1, (Finset.mem_filter.mp i.2).2⟩
      invFun := fun i ↦ ⟨⟨i.1, hEpre i.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hEpre_card : E_pre_in_B.card = E_pre.card := by
    rw [← Fintype.card_coe, ← Fintype.card_coe]
    exact Fintype.card_congr ePre
  let sharedMat (A₁ : Matrix B_slots (Fin N) (ZMod 2)) (v : Fin N → ZMod 2) :
      Matrix E_shared (Fin N) (ZMod 2) :=
    Matrix.of fun i c ↦ if hi : i.1 ∈ B_slots then A₁ ⟨i.1, hi⟩ c else v c
  let assemble (A₁ : Matrix B_slots (Fin N) (ZMod 2)) (v : Fin N → ZMod 2)
      (A_extra : Matrix E_extra (Fin N) (ZMod 2))
      (A_unused : Matrix R_unused (Fin N) (ZMod 2)) : Matrix (Fin T') (Fin N) (ZMod 2) :=
    Matrix.of fun r c ↦ match eFour.symm r with
      | Sum.inl (Sum.inl i) => A₁ i c
      | Sum.inl (Sum.inr ()) => v c
      | Sum.inr (Sum.inl j) => A_extra j c
      | Sum.inr (Sum.inr k) => A_unused k c
  have hasm_B : ∀ A₁ v A_extra A_unused,
      (assemble A₁ v A_extra A_unused).submatrix (fun i : B_slots ↦ i.1) id = A₁ := by
    intro A₁ v A_extra A_unused
    ext i c
    have hsymm : eFour.symm i.1 = Sum.inl (Sum.inl i) :=
      eFour.symm_apply_apply (Sum.inl (Sum.inl i))
    simp [assemble, hsymm]
  have hasm_t0 : ∀ A₁ v A_extra A_unused, assemble A₁ v A_extra A_unused t₀ = v := by
    intro A₁ v A_extra A_unused
    ext c
    have hsymm : eFour.symm t₀ = Sum.inl (Sum.inr ()) :=
      eFour.symm_apply_apply (Sum.inl (Sum.inr ()))
    simp [assemble, hsymm]
  have hasm_extra : ∀ A₁ v A_extra A_unused,
      (assemble A₁ v A_extra A_unused).submatrix (fun j : E_extra ↦ j.1) id = A_extra := by
    intro A₁ v A_extra A_unused
    ext j c
    have hsymm : eFour.symm j.1 = Sum.inr (Sum.inl j) :=
      eFour.symm_apply_apply (Sum.inr (Sum.inl j))
    simp [assemble, hsymm]
  have hasm_unused : ∀ A₁ v A_extra A_unused,
      (assemble A₁ v A_extra A_unused).submatrix (fun k : R_unused ↦ k.1) id = A_unused := by
    intro A₁ v A_extra A_unused
    ext k c
    have hsymm : eFour.symm k.1 = Sum.inr (Sum.inr k) :=
      eFour.symm_apply_apply (Sum.inr (Sum.inr k))
    simp [assemble, hsymm]
  have hasm_shared : ∀ A₁ v A_extra A_unused,
      (assemble A₁ v A_extra A_unused).submatrix (fun i : E_shared ↦ i.1) id =
        sharedMat A₁ v := by
    intro A₁ v A_extra A_unused
    ext i c
    by_cases hi : i.1 ∈ B_slots
    · have hsymm : eFour.symm i.1 = Sum.inl (Sum.inl ⟨i.1, hi⟩) :=
        eFour.symm_apply_apply (Sum.inl (Sum.inl ⟨i.1, hi⟩))
      simp [assemble, sharedMat, hi, hsymm]
    · have hit0 : i.1 = t₀ := by
        have hm := Finset.mem_insert.mp (hEshared_sub i.2)
        exact hm.resolve_right hi
      have hsymm : eFour.symm i.1 = Sum.inl (Sum.inr ()) := by
        rw [hit0]
        exact eFour.symm_apply_apply (Sum.inl (Sum.inr ()))
      simp [assemble, sharedMat, hi, hsymm]
  have hpre_rank : ∀ A : Matrix (Fin T') (Fin N) (ZMod 2),
      (A.submatrix (fun i : E_pre ↦ (i : Fin T')) id).rank =
        ((A.submatrix (fun i : B_slots ↦ (i : Fin T')) id).submatrix
          (fun i : E_pre_in_B ↦ (i : B_slots)) id).rank := by
    intro A
    have hcomp :
        ((A.submatrix (fun i : B_slots ↦ (i : Fin T')) id).submatrix
            (fun i : E_pre_in_B ↦ (i : B_slots)) id) =
          (A.submatrix (fun i : E_pre ↦ (i : Fin T')) id).submatrix
            ePre (Equiv.refl (Fin N)) := by
      ext i c; rfl
    rw [hcomp, Matrix.rank_submatrix]
  have hdec_iff : ∀ A : Matrix (Fin T') (Fin N) (ZMod 2),
      bobDecodeEvent T M ξB A ↔
        (A.submatrix (fun i : B_slots ↦ (i : Fin T')) id).rank = N - 1 ∧
          A t₀ ∉ LinearMap.range
            (A.submatrix (fun i : B_slots ↦ (i : Fin T')) id).vecMulLinear := by
    intro A
    rw [bobDecodeEvent_def, dite_eq_left_of_eq_true (eq_true ⟨hT1, hTT'⟩), ← bobRowSpace_def]
    exact ⟨fun ⟨_, hr, _, hv⟩ ↦ ⟨hr, hv⟩, fun ⟨hr, hv⟩ ↦ ⟨hcard, hr, ht₀, hv⟩⟩
  let eFourMat : Matrix (Fin T') (Fin N) (ZMod 2) ≃
      (Matrix B_slots (Fin N) (ZMod 2) × (Fin N → ZMod 2)) ×
      (Matrix E_extra (Fin N) (ZMod 2) × Matrix R_unused (Fin N) (ZMod 2)) :=
    { toFun := fun A ↦
        ((A.submatrix (fun i : B_slots ↦ i.1) id, A t₀),
          (A.submatrix (fun j : E_extra ↦ j.1) id, A.submatrix (fun k : R_unused ↦ k.1) id))
      invFun := fun q ↦ assemble q.1.1 q.1.2 q.2.1 q.2.2
      left_inv := fun A ↦ by
        ext r c
        have hsymm : ∀ x, eFour (eFour.symm x) = x := eFour.apply_symm_apply
        cases h : eFour.symm r with
        | inl ab =>
          cases ab with
          | inl i =>
            have hr : r = i.1 := (hsymm r).symm.trans (congr_arg eFour h)
            subst hr; simp [assemble, h]
          | inr u =>
            cases u
            have hr : r = t₀ := (hsymm r).symm.trans (congr_arg eFour h)
            subst hr; simp [assemble, h]
        | inr jk =>
          cases jk with
          | inl j =>
            have hr : r = j.1 := (hsymm r).symm.trans (congr_arg eFour h)
            subst hr; simp [assemble, h]
          | inr k =>
            have hr : r = k.1 := (hsymm r).symm.trans (congr_arg eFour h)
            subst hr; simp [assemble, h]
      right_inv := fun q ↦ by
        rcases q with ⟨⟨A₁, v⟩, ⟨A_extra, A_unused⟩⟩
        exact Prod.ext (Prod.ext (hasm_B _ _ _ _) (hasm_t0 _ _ _ _))
          (Prod.ext (hasm_extra _ _ _ _) (hasm_unused _ _ _ _)) }
  let P₁ := { A₁ : Matrix B_slots (Fin N) (ZMod 2) //
    A₁.rank = N - 1 ∧ (A₁.submatrix (fun i : E_pre_in_B ↦ (i : B_slots)) id).rank = rPre }
  let Top := (A₁ : P₁) × { v : Fin N → ZMod 2 // v ∉ LinearMap.range A₁.1.vecMulLinear }
  let Target := { A : Matrix (Fin T') (Fin N) (ZMod 2) //
    bobDecodeEvent T M ξB A ∧
      (A.submatrix (fun i : E_pre ↦ (i : Fin T')) id).rank = rPre ∧
      (A.submatrix (fun i : E_all ↦ (i : Fin T')) id).rank = r' }
  have htarget_iff : ∀ A : Matrix (Fin T') (Fin N) (ZMod 2),
      (bobDecodeEvent T M ξB A ∧
        (A.submatrix (fun i : E_pre ↦ (i : Fin T')) id).rank = rPre ∧
        (A.submatrix (fun i : E_all ↦ (i : Fin T')) id).rank = r') ↔
      (((eFourMat A).1.1.rank = N - 1 ∧
          ((eFourMat A).1.1.submatrix (fun i : E_pre_in_B ↦ (i : B_slots)) id).rank = rPre) ∧
        (eFourMat A).1.2 ∉ LinearMap.range (eFourMat A).1.1.vecMulLinear ∧
        (Matrix.fromRows (sharedMat (eFourMat A).1.1 (eFourMat A).1.2)
          (eFourMat A).2.1).rank = r') := by
    intro A
    have hsh : sharedMat (A.submatrix (fun i : B_slots ↦ i.1) id) (A t₀) =
        A.submatrix (fun i : E_shared ↦ i.1) id := by
      ext i c
      by_cases hi : i.1 ∈ B_slots <;> simp [sharedMat, hi]
      have hit0 : i.1 = t₀ := (Finset.mem_insert.mp (hEshared_sub i.2)).resolve_right hi
      simp [hit0]
    simp only [eFourMat, Equiv.coe_fn_mk]
    rw [hdec_iff, hpre_rank, hsh, ← rank_submatrix_union_eq_fromRows E_shared E_extra A]
    tauto
  let eSigma : { q : (Matrix B_slots (Fin N) (ZMod 2) × (Fin N → ZMod 2)) ×
        (Matrix E_extra (Fin N) (ZMod 2) × Matrix R_unused (Fin N) (ZMod 2)) //
      ((q.1.1.rank = N - 1 ∧
          (q.1.1.submatrix (fun i : E_pre_in_B ↦ (i : B_slots)) id).rank = rPre) ∧
        q.1.2 ∉ LinearMap.range q.1.1.vecMulLinear ∧
        (Matrix.fromRows (sharedMat q.1.1 q.1.2) q.2.1).rank = r') } ≃
      ((p : Top) × { A_extra : Matrix E_extra (Fin N) (ZMod 2) //
        (Matrix.fromRows (sharedMat p.1.1 p.2.1) A_extra).rank = r' }) ×
      Matrix R_unused (Fin N) (ZMod 2) :=
    { toFun := fun ⟨⟨⟨A₁, v⟩, ⟨A_extra, A_unused⟩⟩, ⟨⟨hA₁, hpre⟩, hv, hfrom⟩⟩ ↦
        (⟨⟨⟨A₁, hA₁, hpre⟩, ⟨v, hv⟩⟩, ⟨A_extra, hfrom⟩⟩, A_unused)
      invFun := fun ⟨⟨⟨⟨A₁, hA₁, hpre⟩, ⟨v, hv⟩⟩, ⟨A_extra, hfrom⟩⟩, A_unused⟩ ↦
        ⟨⟨⟨A₁, v⟩, ⟨A_extra, A_unused⟩⟩, ⟨⟨hA₁, hpre⟩, hv, hfrom⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let bij : Target ≃
      ((p : Top) × { A_extra : Matrix E_extra (Fin N) (ZMod 2) //
        (Matrix.fromRows (sharedMat p.1.1 p.2.1) A_extra).rank = r' }) ×
      Matrix R_unused (Fin N) (ZMod 2) :=
    (Equiv.subtypeEquiv eFourMat htarget_iff).trans eSigma
  have hshared_rank : ∀ p : Top, (sharedMat p.1.1 p.2.1).rank = rPre + z := by
    rintro ⟨⟨A₁, hA₁, hE₁⟩, ⟨v, hv⟩⟩
    have hdec₀ : bobDecodeEvent T M ξB (assemble A₁ v 0 0) :=
      (hdec_iff (assemble A₁ v 0 0)).mpr (by rw [hasm_B, hasm_t0]; exact ⟨hA₁, hv⟩)
    have hpre₀ : ((assemble A₁ v 0 0).submatrix (fun i : E_pre ↦ (i : Fin T')) id).rank =
        rPre := by
      rw [hpre_rank, hasm_B]; exact hE₁
    have hsh₀ := sharedSubmatrix_rank_eq hN hNT hTT' hdec₀ hEpre hz hpre₀
    rw [← hasm_shared A₁ v 0 0]
    exact (rank_submatrix_congr_finset rfl (assemble A₁ v 0 0)).trans hsh₀
  have hR_card : R_unused.card = T' - M - E_extra.card := by
    have hins : (insert t₀ B_slots).card = M := by
      rw [Finset.card_insert_of_notMem ht₀B, hcard]
      omega
    have hS : S_extra.card = T' - M := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, hins]
    rw [Finset.card_sdiff_of_subset hEextra, hS]
  have hmatR :
      Nat.card (Matrix R_unused (Fin N) (ZMod 2)) = 2 ^ ((T' - M - E_extra.card) * N) := by
    let eR : Fin R_unused.card ≃ R_unused := (Finset.equivFin R_unused).symm
    let eMat : Matrix R_unused (Fin N) (ZMod 2) ≃ Matrix (Fin R_unused.card) (Fin N) (ZMod 2) :=
      { toFun := fun W ↦ W.submatrix eR id
        invFun := fun W ↦ W.submatrix eR.symm id
        left_inv := fun W ↦ by ext i j; simp
        right_inv := fun W ↦ by ext i j; simp }
    rw [Nat.card_congr eMat, Nat.card_eq_fintype_card, card_matrix_fin_zmod_two, hR_card]
  let eE : Fin E_extra.card ≃ E_extra := (Finset.equivFin E_extra).symm
  have hmatE : ∀ p : Top,
      Nat.card { A_extra : Matrix E_extra (Fin N) (ZMod 2) //
          (Matrix.fromRows (sharedMat p.1.1 p.2.1) A_extra).rank = r' } =
        2 ^ (E_extra.card * (rPre + z)) *
          Nat.card { W : Matrix (Fin E_extra.card) (Fin (N - (rPre + z))) (ZMod 2) //
            W.rank = r' - (rPre + z) } := by
    intro p
    rw [Matrix.natCard_fromRows_rank_eq (sharedMat p.1.1 p.2.1) r', hshared_rank p,
      ite_eq_left hr'1, ZMod.card, Fintype.card_coe, Fintype.card_fin]
    congr 1
    refine Nat.card_congr
      { toFun := fun W ↦
          ⟨W.1.submatrix eE id, (Matrix.rank_submatrix _ eE (Equiv.refl _)).trans W.2⟩
        invFun := fun W ↦ ⟨W.1.submatrix eE.symm id,
          (Matrix.rank_submatrix _ eE.symm (Equiv.refl _)).trans W.2⟩
        left_inv := fun W ↦ Subtype.ext (by ext i j; simp)
        right_inv := fun W ↦ Subtype.ext (by ext i j; simp) }
  have hcard_target :
      Nat.card Target =
        (Nat.card Top *
          (2 ^ (E_extra.card * (rPre + z)) *
            Nat.card { W : Matrix (Fin E_extra.card) (Fin (N - (rPre + z))) (ZMod 2) //
              W.rank = r' - (rPre + z) })) *
          2 ^ ((T' - M - E_extra.card) * N) := by
    rw [Nat.card_congr bij, Nat.card_prod, hmatR]
    congr 1
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
    have hconst :
        (∑ p : Top, Fintype.card { A_extra : Matrix E_extra (Fin N) (ZMod 2) //
            (Matrix.fromRows (sharedMat p.1.1 p.2.1) A_extra).rank = r' }) =
          ∑ _p : Top,
            2 ^ (E_extra.card * (rPre + z)) *
              Nat.card { W : Matrix (Fin E_extra.card) (Fin (N - (rPre + z))) (ZMod 2) //
                W.rank = r' - (rPre + z) } := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [← Nat.card_eq_fintype_card, hmatE p]
    rw [hconst, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
  have hcard_Top :
      Nat.card Top = Nat.card P₁ * 2 ^ (N - 1) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
    have hconst :
        (∑ A₁ : P₁,
            Fintype.card { v : Fin N → ZMod 2 // v ∉ LinearMap.range A₁.1.vecMulLinear }) =
          ∑ _A₁ : P₁, 2 ^ (N - 1) := by
      refine Finset.sum_congr rfl fun A₁ _ ↦ ?_
      rw [← Nat.card_eq_fintype_card, natCard_notMem_range_vecMulLinear, A₁.2.1]
      have h2N : 2 ^ N = 2 ^ (N - 1) + 2 ^ (N - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hN, pow_succ, mul_two]
      rw [h2N, Nat.add_sub_cancel]
    rw [hconst, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
  let eB : Fin (M - 1) ≃ B_slots :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])).symm
  let S_pre_fin : Finset (Fin (M - 1)) := E_pre_in_B.map eB.symm.toEmbedding
  have hSpre_card : S_pre_fin.card = E_pre.card := by
    rw [Finset.card_map, hEpre_card]
  have hcard_P1 :
      Nat.card P₁ =
        Nat.card { A₁ : Matrix (Fin (M - 1)) (Fin N) (ZMod 2) //
          A₁.rank = N - 1 ∧
            (A₁.submatrix (fun i : S_pre_fin ↦ (i : Fin (M - 1))) id).rank = rPre } := by
    let eSub : E_pre_in_B ≃ S_pre_fin :=
      { toFun := fun i ↦ ⟨eB.symm i.1, Finset.mem_map.mpr ⟨i.1, i.2, rfl⟩⟩
        invFun := fun j ↦ ⟨eB j.1, by
          rcases Finset.mem_map.mp j.2 with ⟨i, hi, hij⟩
          change eB.symm i = j.1 at hij
          simpa [← hij] using hi⟩
        left_inv := fun _ ↦ Subtype.ext (eB.apply_symm_apply _)
        right_inv := fun _ ↦ Subtype.ext (eB.symm_apply_apply _) }
    refine Nat.card_congr
      { toFun := fun A₁ ↦
          ⟨A₁.1.submatrix eB id, (Matrix.rank_submatrix _ eB (Equiv.refl _)).trans A₁.2.1, ?_⟩
        invFun := fun A₁ ↦
          ⟨A₁.1.submatrix eB.symm id,
            (Matrix.rank_submatrix _ eB.symm (Equiv.refl _)).trans A₁.2.1, ?_⟩
        left_inv := fun A₁ ↦ Subtype.ext (by ext i j; simp)
        right_inv := fun A₁ ↦ Subtype.ext (by ext i j; simp) }
    · have hcomp : ((A₁.1.submatrix eB id).submatrix (fun i : S_pre_fin ↦ (i : Fin (M - 1))) id) =
          (A₁.1.submatrix (fun i : E_pre_in_B ↦ (i : B_slots)) id).submatrix eSub.symm
            (Equiv.refl (Fin N)) := by
        ext j c; rfl
      rw [hcomp, Matrix.rank_submatrix]
      exact A₁.2.2
    · have hcomp : ((A₁.1.submatrix eB.symm id).submatrix
            (fun i : E_pre_in_B ↦ (i : B_slots)) id) =
          (A₁.1.submatrix (fun j : S_pre_fin ↦ (j : Fin (M - 1))) id).submatrix eSub
            (Equiv.refl (Fin N)) := by
        ext i c; rfl
      rw [hcomp, Matrix.rank_submatrix]
      exact A₁.2.2
  change (Nat.card Target : ℝ) * ((2 : ℝ) ^ (T' * N))⁻¹ = _
  rw [hcard_target, hcard_Top, hcard_P1]
  push_cast
  rw [cast_natCard_rank_and_submatrix_eq (by omega) (by omega) S_pre_fin rPre, hSpre_card,
    cast_natCard_rank_eq_mul_rankProbPsi]
  have hEcard_le : E_extra.card ≤ T' - M := by
    have h1 : E_extra.card ≤ S_extra.card := Finset.card_le_card hEextra
    have hins : (insert t₀ B_slots).card = M := by
      rw [Finset.card_insert_of_notMem ht₀B, hcard]
      omega
    have hS : S_extra.card = T' - M := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, hins]
    omega
  have hexp :
      ((M - 1) * N + (N - 1) + E_extra.card * (rPre + z) + E_extra.card * (N - (rPre + z)) +
          (T' - M - E_extra.card) * N : ℕ) + 1 = T' * N := by
    have h1 : E_extra.card * (rPre + z) + E_extra.card * (N - (rPre + z)) = E_extra.card * N := by
      rw [← mul_add]
      congr 1
      omega
    have h2 : E_extra.card * N + (T' - M - E_extra.card) * N = (T' - M) * N := by
      rw [← add_mul]
      congr 1
      omega
    have h3 : (M - 1) * N + (T' - M) * N = (T' - 1) * N := by
      rw [← add_mul]
      congr 1
      omega
    have h4 : (T' - 1) * N + N = T' * N := by
      have h1T' : 1 ≤ T' := by omega
      conv_rhs => rw [← Nat.sub_add_cancel h1T', add_mul, one_mul]
    omega
  have hpow :
      (2 : ℝ) ^ ((M - 1) * N) * (2 : ℝ) ^ (N - 1) * (2 : ℝ) ^ (E_extra.card * (rPre + z)) *
          (2 : ℝ) ^ (E_extra.card * (N - (rPre + z))) *
          (2 : ℝ) ^ ((T' - M - E_extra.card) * N) * ((2 : ℝ) ^ (T' * N))⁻¹ =
        (2 : ℝ)⁻¹ := by
    rw [← pow_add, ← pow_add, ← pow_add, ← pow_add, ← div_eq_mul_inv, div_eq_iff (by positivity)]
    have h2eq : (2 : ℝ)⁻¹ * (2 : ℝ) ^ (T' * N) * 2 = (2 : ℝ) ^ (T' * N) := by ring
    apply mul_right_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)
    rw [← pow_succ, hexp, h2eq]
  calc ((2 : ℝ) ^ ((M - 1) * N) * rankProbPsi (M - 1) N (N - 1) *
          submatrixRankTheta (M - 1) N (N - 1) E_pre.card rPre * (2 : ℝ) ^ (N - 1) *
          ((2 : ℝ) ^ (E_extra.card * (rPre + z)) *
            ((2 : ℝ) ^ (E_extra.card * (N - (rPre + z))) *
              rankProbPsi E_extra.card (N - (rPre + z)) (r' - (rPre + z)))) *
          (2 : ℝ) ^ ((T' - M - E_extra.card) * N)) * ((2 : ℝ) ^ (T' * N))⁻¹
      = rankProbPsi (M - 1) N (N - 1) *
          ((2 : ℝ) ^ ((M - 1) * N) * (2 : ℝ) ^ (N - 1) *
            (2 : ℝ) ^ (E_extra.card * (rPre + z)) *
            (2 : ℝ) ^ (E_extra.card * (N - (rPre + z))) *
            (2 : ℝ) ^ ((T' - M - E_extra.card) * N) * ((2 : ℝ) ^ (T' * N))⁻¹) *
          submatrixRankTheta (M - 1) N (N - 1) E_pre.card rPre *
          rankProbPsi E_extra.card (N - (rPre + z)) (r' - (rPre + z)) := by ring
    _ = rankProbPsi (M - 1) N (N - 1) * (2 : ℝ)⁻¹ *
          submatrixRankTheta (M - 1) N (N - 1) E_pre.card rPre *
          rankProbPsi E_extra.card (N - (rPre + z)) (r' - (rPre + z)) := by rw [hpow]
    _ = (rankProbPsi (M - 1) N (N - 1) / 2) *
          submatrixRankTheta (M - 1) N (N - 1) E_pre.card rPre *
          rankProbPsi E_extra.card (N - (rPre + z)) (r' - (rPre + z)) := by rw [div_eq_mul_inv]

private lemma sum_eve_notMem_given_bob {N T T' M : ℕ}
    (hN : 1 ≤ N) (hNT : N ≤ T) (hTT' : T ≤ T') (pE : ℝ) (hM : M ∈ Finset.Icc N T)
    {s : Fin N → ZMod 2} (hs : s ≠ 0) {ξB : Fin T' → Bool}
    (hcard : (bobSlotSet ξB (T - 1)).card = M - 1) (ht₀ : ξB ⟨T - 1, by omega⟩ = true) :
    (∑ ξE : Fin T' → Bool, bernoulliPatternWeight pE ξE *
        ((Nat.card { A : Matrix (Fin T') (Fin N) (ZMod 2) //
            bobDecodeEvent T M ξB A ∧ s ∉ eveRowSpace ξE A } : ℝ) *
          ((2 : ℝ) ^ (T' * N))⁻¹)) =
      (rankProbPsi (M - 1) N (N - 1) / 2) * condAsyncProb N pE T' M := by
  classical
  have hNM : N ≤ M := (Finset.mem_Icc.mp hM).1
  have hMT : M ≤ T := (Finset.mem_Icc.mp hM).2
  have hT1 : 1 ≤ T := le_trans hN hNT
  let t₀ : Fin T' := ⟨T - 1, by omega⟩
  let B_slots : Finset (Fin T') := bobSlotSet ξB (T - 1)
  have ht₀B : t₀ ∉ B_slots := by simp [B_slots, t₀]
  let S_extra : Finset (Fin T') := Finset.univ \ insert t₀ B_slots
  have hdisj : Disjoint B_slots S_extra := by
    rw [Finset.disjoint_left]
    intro i hiB hiS
    exact (Finset.mem_sdiff.mp hiS).2 (Finset.mem_insert_of_mem hiB)
  have ht₀S : t₀ ∉ S_extra := fun h ↦ (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self t₀ _)
  have hS_extra_card : S_extra.card = T' - M := by
    have hins : (insert t₀ B_slots).card = M := by
      rw [Finset.card_insert_of_notMem ht₀B, hcard]
      omega
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, hins]
  let mkPre (ξPre : B_slots → Bool) : Finset (Fin T') :=
    (Finset.univ.filter fun i : B_slots ↦ ξPre i = true).map ⟨Subtype.val, Subtype.val_injective⟩
  let mkExtra (ξExtra : S_extra → Bool) : Finset (Fin T') :=
    (Finset.univ.filter fun i : S_extra ↦ ξExtra i = true).map
      ⟨Subtype.val, Subtype.val_injective⟩
  let mkAll (zBool : Bool) (ξPre : B_slots → Bool) (ξExtra : S_extra → Bool) : Finset (Fin T') :=
    (if zBool = true then insert t₀ (mkPre ξPre) else mkPre ξPre) ∪ mkExtra ξExtra
  have heve_eq : ∀ ξE : Fin T' → Bool,
      eveSlotSet ξE = mkAll (ξE t₀) (fun i : B_slots ↦ ξE i.1) (fun i : S_extra ↦ ξE i.1) := by
    intro ξE
    ext i
    simp only [mem_eveSlotSet, mkAll, mkPre, mkExtra, Finset.mem_union, Finset.mem_map,
      Finset.mem_filter, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk, Subtype.exists]
    constructor
    · intro hiE
      by_cases hiB : i ∈ B_slots
      · left
        by_cases hzt : ξE t₀ = true
        · simp only [hzt, ↓reduceIte, Finset.mem_insert, Finset.mem_map, Finset.mem_filter,
            Finset.mem_univ, true_and, Function.Embedding.coeFn_mk, Subtype.exists]
          exact .inr ⟨i, hiB, hiE, rfl⟩
        · simp only [hzt, Bool.false_eq_true, ↓reduceIte, Finset.mem_map, Finset.mem_filter,
            Finset.mem_univ, true_and, Function.Embedding.coeFn_mk, Subtype.exists]
          exact ⟨i, hiB, hiE, rfl⟩
      · by_cases hit : i = t₀
        · subst hit
          left
          simp only [hiE, ↓reduceIte, Finset.mem_insert, true_or]
        · right
          refine ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩, hiE, rfl⟩
          simp [hiB, hit]
    · rintro (hL | ⟨j, _, hjE, rfl⟩)
      · by_cases hzt : ξE t₀ = true
        · simp only [hzt, ↓reduceIte, Finset.mem_insert, Finset.mem_map, Finset.mem_filter,
            Finset.mem_univ, true_and, Function.Embedding.coeFn_mk, Subtype.exists] at hL
          rcases hL with rfl | ⟨j, _, hjE, rfl⟩
          · exact hzt
          · exact hjE
        · simp only [hzt, Bool.false_eq_true, ↓reduceIte, Finset.mem_map, Finset.mem_filter,
            Finset.mem_univ, true_and, Function.Embedding.coeFn_mk, Subtype.exists] at hL
          rcases hL with ⟨j, _, hjE, rfl⟩
          exact hjE
      · exact hjE
  have hsplit := sum_bernoulli_split_three B_slots S_extra hdisj t₀ ht₀B ht₀S pE
    (fun zBool ξPre ξExtra ↦
      (Nat.card { A : Matrix (Fin T') (Fin N) (ZMod 2) //
          bobDecodeEvent T M ξB A ∧
            s ∉ Submodule.span (ZMod 2)
              (A.row '' (mkAll zBool ξPre ξExtra : Set (Fin T'))) } : ℝ) *
        ((2 : ℝ) ^ (T' * N))⁻¹)
  have hrewrite :
      (∑ ξE : Fin T' → Bool, bernoulliPatternWeight pE ξE *
          ((Nat.card { A : Matrix (Fin T') (Fin N) (ZMod 2) //
              bobDecodeEvent T M ξB A ∧ s ∉ eveRowSpace ξE A } : ℝ) *
            ((2 : ℝ) ^ (T' * N))⁻¹)) =
        ∑ ξE : Fin T' → Bool, (∏ i : Fin T', if ξE i then pE else 1 - pE) *
          ((Nat.card { A : Matrix (Fin T') (Fin N) (ZMod 2) //
              bobDecodeEvent T M ξB A ∧
                s ∉ Submodule.span (ZMod 2)
                  (A.row '' (mkAll (ξE t₀) (fun i : B_slots ↦ ξE i.1)
                    (fun i : S_extra ↦ ξE i.1) : Set (Fin T'))) } : ℝ) *
            ((2 : ℝ) ^ (T' * N))⁻¹) := by
    refine Finset.sum_congr rfl fun ξE _ ↦ ?_
    rw [bernoulliPatternWeight_def]
    congr 3
    refine Nat.card_congr (Equiv.subtypeEquivRight fun A ↦ ?_)
    rw [eveRowSpace_def, range_submatrix_finset_eq_span, heve_eq ξE]
  rw [hrewrite, hsplit]
  have hinner_eval : ∀ (z : ℕ) (hz : z ∈ Finset.range 2)
      (ξPre : B_slots → Bool) (ξExtra : S_extra → Bool),
      (Nat.card { A : Matrix (Fin T') (Fin N) (ZMod 2) //
          bobDecodeEvent T M ξB A ∧
            s ∉ Submodule.span (ZMod 2)
              (A.row '' (mkAll (decide (z = 1)) ξPre ξExtra : Set (Fin T'))) } : ℝ) *
          ((2 : ℝ) ^ (T' * N))⁻¹ =
        (rankProbPsi (M - 1) N (N - 1) / 2) *
          ∑ rPre ∈ Finset.range (min (Finset.univ.filter fun i : B_slots ↦ ξPre i = true).card
              (N - 1) + 1),
            submatrixRankTheta (M - 1) N (N - 1)
              (Finset.univ.filter fun i : B_slots ↦ ξPre i = true).card rPre *
            ∑ r' ∈ Finset.Icc (rPre + z) (N - 1),
              rankProbPsi (Finset.univ.filter fun i : S_extra ↦ ξExtra i = true).card
                (N - (rPre + z)) (r' - (rPre + z)) *
                (((2 : ℝ) ^ N - (2 : ℝ) ^ r') / ((2 : ℝ) ^ N - 1)) := by
    intro z hz ξPre ξExtra
    have hz2 : z < 2 := Finset.mem_range.mp hz
    let E_pre := mkPre ξPre
    let E_extra := mkExtra ξExtra
    let kPre := (Finset.univ.filter fun i : B_slots ↦ ξPre i = true).card
    let kExtra := (Finset.univ.filter fun i : S_extra ↦ ξExtra i = true).card
    have hEpre_sub : E_pre ⊆ B_slots := by
      intro i hi
      simp only [E_pre, mkPre, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk, Subtype.exists] at hi
      rcases hi with ⟨j, hj, _, rfl⟩
      exact hj
    have hEextra_sub : E_extra ⊆ S_extra := by
      intro i hi
      simp only [E_extra, mkExtra, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk, Subtype.exists] at hi
      rcases hi with ⟨j, hj, _, rfl⟩
      exact hj
    have hEpre_card : E_pre.card = kPre := Finset.card_map _
    have hEextra_card : E_extra.card = kExtra := Finset.card_map _
    let E_shared : Finset (Fin T') := if z = 1 then insert t₀ E_pre else E_pre
    let E_all : Finset (Fin T') := E_shared ∪ E_extra
    have hAll_eq : mkAll (decide (z = 1)) ξPre ξExtra = E_all := by
      simp only [mkAll, E_all, E_shared, E_pre, E_extra, decide_eq_true_eq]
    rw [hAll_eq]
    have hpart_nat :
        Nat.card { A : Matrix (Fin T') (Fin N) (ZMod 2) //
            bobDecodeEvent T M ξB A ∧
              s ∉ Submodule.span (ZMod 2) (A.row '' (E_all : Set (Fin T'))) } =
          ∑ rPre ∈ Finset.range (min kPre (N - 1) + 1),
            ∑ r' ∈ Finset.Icc (rPre + z) (N - 1),
              Nat.card { A : Matrix (Fin T') (Fin N) (ZMod 2) //
                (bobDecodeEvent T M ξB A ∧
                  (A.submatrix (fun i : E_pre ↦ (i : Fin T')) id).rank = rPre) ∧
                (A.submatrix (fun i : E_all ↦ (i : Fin T')) id).rank = r' ∧
                s ∉ Submodule.span (ZMod 2) (A.row '' (E_all : Set (Fin T'))) } := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      have hbi :
          (Finset.univ.filter fun A : Matrix (Fin T') (Fin N) (ZMod 2) ↦
              bobDecodeEvent T M ξB A ∧
                s ∉ Submodule.span (ZMod 2) (A.row '' (E_all : Set (Fin T')))) =
            (Finset.range (min kPre (N - 1) + 1)).biUnion fun rPre ↦
              (Finset.Icc (rPre + z) (N - 1)).biUnion fun r' ↦
                Finset.univ.filter fun A : Matrix (Fin T') (Fin N) (ZMod 2) ↦
                  (bobDecodeEvent T M ξB A ∧
                    (A.submatrix (fun i : E_pre ↦ (i : Fin T')) id).rank = rPre) ∧
                  (A.submatrix (fun i : E_all ↦ (i : Fin T')) id).rank = r' ∧
                  s ∉ Submodule.span (ZMod 2) (A.row '' (E_all : Set (Fin T'))) := by
        ext A
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_range, Finset.mem_Icc]
        constructor
        · rintro ⟨hdec, hns⟩
          refine ⟨(A.submatrix (fun i : E_pre ↦ (i : Fin T')) id).rank, ?_,
            (A.submatrix (fun i : E_all ↦ (i : Fin T')) id).rank, ?_,
            ⟨⟨hdec, rfl⟩, rfl, hns⟩⟩
          · have h1 : (A.submatrix (fun i : E_pre ↦ (i : Fin T')) id).rank ≤ kPre := by
              simpa [Fintype.card_coe, hEpre_card] using
                Matrix.rank_le_card_height (A.submatrix (fun i : E_pre ↦ (i : Fin T')) id)
            have h2 : (A.submatrix (fun i : E_pre ↦ (i : Fin T')) id).rank ≤ N - 1 := by
              have hdec' := hdec
              rw [bobDecodeEvent_def, dite_eq_left_of_eq_true (eq_true ⟨hT1, hTT'⟩)] at hdec'
              exact (rank_submatrix_mono hEpre_sub A).trans_eq hdec'.2.1
            exact Nat.lt_succ_of_le (le_min h1 h2)
          · have hsh := sharedSubmatrix_rank_eq hN hNT hTT' hdec hEpre_sub hz2 rfl
            have hlo : (A.submatrix (fun i : E_pre ↦ (i : Fin T')) id).rank + z ≤
                (A.submatrix (fun i : E_all ↦ (i : Fin T')) id).rank :=
              hsh ▸ rank_submatrix_mono Finset.subset_union_left A
            have hhi : (A.submatrix (fun i : E_all ↦ (i : Fin T')) id).rank ≤ N - 1 :=
              rank_submatrix_le_sub_one_of_notMem hN hns
            exact ⟨hlo, hhi⟩
        · rintro ⟨_, _, _, _, ⟨⟨hdec, _⟩, _, hns⟩⟩
          exact ⟨hdec, hns⟩
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun rPre _ ↦ ?_
        rw [Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun r' _ ↦ ?_
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
        · intro r₁ _ r₂ _ hne
          exact Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ hne (h₁.2.1.symm.trans h₂.2.1)
      · intro r₁ _ r₂ _ hne
        refine Finset.disjoint_left.mpr fun A hA1 hA2 ↦ ?_
        simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, Finset.mem_univ,
          true_and] at hA1 hA2
        rcases hA1 with ⟨_, _, ⟨⟨_, hr₁⟩, _⟩⟩
        rcases hA2 with ⟨_, _, ⟨⟨_, hr₂⟩, _⟩⟩
        exact hne (hr₁.symm.trans hr₂)
    rw [hpart_nat]
    push_cast
    rw [Finset.sum_mul]
    have hP_inv : ∀ rPre (g : (Fin N → ZMod 2) ≃ₗ[ZMod 2] (Fin N → ZMod 2))
        (A : Matrix (Fin T') (Fin N) (ZMod 2)),
        (bobDecodeEvent T M ξB (Matrix.of fun i ↦ g (A i)) ∧
            ((Matrix.of fun i ↦ g (A i)).submatrix (fun i : E_pre ↦ (i : Fin T')) id).rank =
              rPre) ↔
          (bobDecodeEvent T M ξB A ∧
            (A.submatrix (fun i : E_pre ↦ (i : Fin T')) id).rank = rPre) := by
      intro rPre g A
      rw [bobDecodeEvent_mapRow_iff, rank_submatrix_mapRow]
    have hdenom_pos : (0 : ℝ) < (2 : ℝ) ^ N - 1 := by
      have h2N : (2 : ℝ) ≤ (2 : ℝ) ^ N := by
        simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hN
      linarith
    have hterm_rPre : ∀ rPre ∈ Finset.range (min kPre (N - 1) + 1),
        (∑ r' ∈ Finset.Icc (rPre + z) (N - 1),
            (Nat.card { A : Matrix (Fin T') (Fin N) (ZMod 2) //
              (bobDecodeEvent T M ξB A ∧
                (A.submatrix (fun i : E_pre ↦ (i : Fin T')) id).rank = rPre) ∧
              (A.submatrix (fun i : E_all ↦ (i : Fin T')) id).rank = r' ∧
              s ∉ Submodule.span (ZMod 2) (A.row '' (E_all : Set (Fin T'))) } : ℝ)) *
            ((2 : ℝ) ^ (T' * N))⁻¹ =
          (rankProbPsi (M - 1) N (N - 1) / 2) *
            (submatrixRankTheta (M - 1) N (N - 1) kPre rPre *
              ∑ r' ∈ Finset.Icc (rPre + z) (N - 1),
                rankProbPsi kExtra (N - (rPre + z)) (r' - (rPre + z)) *
                  (((2 : ℝ) ^ N - (2 : ℝ) ^ r') / ((2 : ℝ) ^ N - 1))) := by
      intro rPre _
      rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r' hr' ↦ ?_
      have hr'1 : rPre + z ≤ r' := (Finset.mem_Icc.mp hr').1
      have hr'2 : r' ≤ N - 1 := (Finset.mem_Icc.mp hr').2
      have havoid := natCard_notMem_span_eq
        (fun A ↦ bobDecodeEvent T M ξB A ∧
          (A.submatrix (fun i : E_pre ↦ (i : Fin T')) id).rank = rPre)
        (hP_inv rPre) E_all r' hs
      have havoid_real :
          (Nat.card { A : Matrix (Fin T') (Fin N) (ZMod 2) //
              (bobDecodeEvent T M ξB A ∧
                (A.submatrix (fun i : E_pre ↦ (i : Fin T')) id).rank = rPre) ∧
              (A.submatrix (fun i : E_all ↦ (i : Fin T')) id).rank = r' ∧
              s ∉ Submodule.span (ZMod 2) (A.row '' (E_all : Set (Fin T'))) } : ℝ) =
            (((2 : ℝ) ^ N - (2 : ℝ) ^ r') / ((2 : ℝ) ^ N - 1)) *
              (Nat.card { A : Matrix (Fin T') (Fin N) (ZMod 2) //
                  bobDecodeEvent T M ξB A ∧
                    (A.submatrix (fun i : E_pre ↦ (i : Fin T')) id).rank = rPre ∧
                    (A.submatrix (fun i : E_all ↦ (i : Fin T')) id).rank = r' } : ℝ) := by
        have hrhs :
            Nat.card { A : Matrix (Fin T') (Fin N) (ZMod 2) //
                (bobDecodeEvent T M ξB A ∧
                  (A.submatrix (fun i : E_pre ↦ (i : Fin T')) id).rank = rPre) ∧
                (A.submatrix (fun i : E_all ↦ (i : Fin T')) id).rank = r' } =
              Nat.card { A : Matrix (Fin T') (Fin N) (ZMod 2) //
                bobDecodeEvent T M ξB A ∧
                  (A.submatrix (fun i : E_pre ↦ (i : Fin T')) id).rank = rPre ∧
                  (A.submatrix (fun i : E_all ↦ (i : Fin T')) id).rank = r' } :=
          Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ and_assoc)
        have hnat :
            (2 ^ N - 1) *
                Nat.card { A : Matrix (Fin T') (Fin N) (ZMod 2) //
                  (bobDecodeEvent T M ξB A ∧
                    (A.submatrix (fun i : E_pre ↦ (i : Fin T')) id).rank = rPre) ∧
                  (A.submatrix (fun i : E_all ↦ (i : Fin T')) id).rank = r' ∧
                  s ∉ Submodule.span (ZMod 2) (A.row '' (E_all : Set (Fin T'))) } =
              (2 ^ N - 2 ^ r') *
                Nat.card { A : Matrix (Fin T') (Fin N) (ZMod 2) //
                  bobDecodeEvent T M ξB A ∧
                    (A.submatrix (fun i : E_pre ↦ (i : Fin T')) id).rank = rPre ∧
                    (A.submatrix (fun i : E_all ↦ (i : Fin T')) id).rank = r' } := by
          rw [← hrhs]
          exact havoid
        have hcast : ((2 ^ N - 1 : ℕ) : ℝ) *
            (Nat.card { A : Matrix (Fin T') (Fin N) (ZMod 2) //
                (bobDecodeEvent T M ξB A ∧
                  (A.submatrix (fun i : E_pre ↦ (i : Fin T')) id).rank = rPre) ∧
                (A.submatrix (fun i : E_all ↦ (i : Fin T')) id).rank = r' ∧
                s ∉ Submodule.span (ZMod 2) (A.row '' (E_all : Set (Fin T'))) } : ℝ) =
              ((2 ^ N - 2 ^ r' : ℕ) : ℝ) *
                (Nat.card { A : Matrix (Fin T') (Fin N) (ZMod 2) //
                    bobDecodeEvent T M ξB A ∧
                      (A.submatrix (fun i : E_pre ↦ (i : Fin T')) id).rank = rPre ∧
                      (A.submatrix (fun i : E_all ↦ (i : Fin T')) id).rank = r' } :
                  ℝ) := by
          have hc := congrArg (Nat.cast (R := ℝ)) hnat
          push_cast at hc
          exact hc
        have h1 : ((2 ^ N - 1 : ℕ) : ℝ) = (2 : ℝ) ^ N - 1 := by
          have : 1 ≤ 2 ^ N := Nat.one_le_pow N 2 (by decide)
          rw [Nat.cast_sub this]; norm_num
        have h2 : ((2 ^ N - 2 ^ r' : ℕ) : ℝ) = (2 : ℝ) ^ N - (2 : ℝ) ^ r' := by
          have : 2 ^ r' ≤ 2 ^ N := Nat.pow_le_pow_right (by decide) (by omega)
          rw [Nat.cast_sub this]; push_cast; rfl
        rw [h1, h2] at hcast
        rw [div_mul_eq_mul_div, eq_div_iff hdenom_pos.ne', mul_comm _ ((2 : ℝ) ^ N - 1)]
        exact hcast
      rw [havoid_real, mul_assoc,
        cast_natCard_bobDecode_submatrix_ranks hN hNT hTT' hM hcard ht₀ hEpre_sub hEextra_sub
          hz2 rPre hr'1 hr'2,
        hEpre_card, hEextra_card]
      ring
    rw [Finset.sum_congr rfl hterm_rPre, ← Finset.mul_sum]
  rw [Finset.sum_congr rfl fun z hz ↦ ?_]
  · rw [condAsyncProb_def]
    have hfactor :
        (∑ z ∈ Finset.range 2,
            pE ^ z * (1 - pE) ^ (1 - z) *
              ((rankProbPsi (M - 1) N (N - 1) / 2) *
                ∑ kPre ∈ Finset.range M,
                  ((M - 1).choose kPre : ℝ) * pE ^ kPre * (1 - pE) ^ (M - 1 - kPre) *
                  ∑ rPre ∈ Finset.range (min kPre (N - 1) + 1),
                    submatrixRankTheta (M - 1) N (N - 1) kPre rPre *
                    ∑ kExtra ∈ Finset.range (T' - M + 1),
                      ((T' - M).choose kExtra : ℝ) * pE ^ kExtra * (1 - pE) ^ (T' - M - kExtra) *
                      ∑ r' ∈ Finset.Icc (rPre + z) (N - 1),
                        rankProbPsi kExtra (N - (rPre + z)) (r' - (rPre + z)) *
                          (((2 : ℝ) ^ N - (2 : ℝ) ^ r') / ((2 : ℝ) ^ N - 1)))) =
          (rankProbPsi (M - 1) N (N - 1) / 2) *
            ∑ z ∈ Finset.range 2,
              pE ^ z * (1 - pE) ^ (1 - z) *
                ∑ kPre ∈ Finset.range M,
                  ((M - 1).choose kPre : ℝ) * pE ^ kPre * (1 - pE) ^ (M - 1 - kPre) *
                  ∑ rPre ∈ Finset.range (min kPre (N - 1) + 1),
                    submatrixRankTheta (M - 1) N (N - 1) kPre rPre *
                    ∑ kExtra ∈ Finset.range (T' - M + 1),
                      ((T' - M).choose kExtra : ℝ) * pE ^ kExtra * (1 - pE) ^ (T' - M - kExtra) *
                      ∑ r' ∈ Finset.Icc (rPre + z) (N - 1),
                        rankProbPsi kExtra (N - (rPre + z)) (r' - (rPre + z)) *
                          (((2 : ℝ) ^ N - (2 : ℝ) ^ r') / ((2 : ℝ) ^ N - 1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ ↦ by ring
    exact hfactor
  · refine congrArg (fun x ↦ pE ^ z * (1 - pE) ^ (1 - z) * x) ?_
    have hPre_eq : ∀ ξPre : B_slots → Bool,
        (∑ ξExtra : S_extra → Bool,
            (∏ i : S_extra, if ξExtra i then pE else 1 - pE) *
              ((Nat.card { A : Matrix (Fin T') (Fin N) (ZMod 2) //
                  bobDecodeEvent T M ξB A ∧
                    s ∉ Submodule.span (ZMod 2)
                      (A.row '' (mkAll (decide (z = 1)) ξPre ξExtra : Set (Fin T'))) } : ℝ) *
                ((2 : ℝ) ^ (T' * N))⁻¹)) =
          (rankProbPsi (M - 1) N (N - 1) / 2) *
            ∑ rPre ∈ Finset.range
                (min (Finset.univ.filter fun i : B_slots ↦ ξPre i = true).card (N - 1) + 1),
              submatrixRankTheta (M - 1) N (N - 1)
                (Finset.univ.filter fun i : B_slots ↦ ξPre i = true).card rPre *
              ∑ kExtra ∈ Finset.range (T' - M + 1),
                ((T' - M).choose kExtra : ℝ) * pE ^ kExtra * (1 - pE) ^ (T' - M - kExtra) *
                ∑ r' ∈ Finset.Icc (rPre + z) (N - 1),
                  rankProbPsi kExtra (N - (rPre + z)) (r' - (rPre + z)) *
                    (((2 : ℝ) ^ N - (2 : ℝ) ^ r') / ((2 : ℝ) ^ N - 1)) := by
      intro ξPre
      let kPre := (Finset.univ.filter fun i : B_slots ↦ ξPre i = true).card
      have hcongrE :
          (∑ ξExtra : S_extra → Bool,
              (∏ i : S_extra, if ξExtra i then pE else 1 - pE) *
                ((Nat.card { A : Matrix (Fin T') (Fin N) (ZMod 2) //
                    bobDecodeEvent T M ξB A ∧
                      s ∉ Submodule.span (ZMod 2)
                        (A.row '' (mkAll (decide (z = 1)) ξPre ξExtra : Set (Fin T'))) } : ℝ) *
                  ((2 : ℝ) ^ (T' * N))⁻¹)) =
            ∑ ξExtra : S_extra → Bool,
              (∏ i : S_extra, if ξExtra i then pE else 1 - pE) *
                ((rankProbPsi (M - 1) N (N - 1) / 2) *
                  ∑ rPre ∈ Finset.range (min kPre (N - 1) + 1),
                    submatrixRankTheta (M - 1) N (N - 1) kPre rPre *
                    ∑ r' ∈ Finset.Icc (rPre + z) (N - 1),
                      rankProbPsi (Finset.univ.filter fun i : S_extra ↦ ξExtra i = true).card
                        (N - (rPre + z)) (r' - (rPre + z)) *
                        (((2 : ℝ) ^ N - (2 : ℝ) ^ r') / ((2 : ℝ) ^ N - 1))) :=
        Finset.sum_congr rfl fun ξExtra _ ↦ by rw [hinner_eval z hz ξPre ξExtra]
      rw [hcongrE,
        sum_bernoulli_by_card (α := S_extra) pE (fun kExtra ↦
          (rankProbPsi (M - 1) N (N - 1) / 2) *
            ∑ rPre ∈ Finset.range (min kPre (N - 1) + 1),
              submatrixRankTheta (M - 1) N (N - 1) kPre rPre *
              ∑ r' ∈ Finset.Icc (rPre + z) (N - 1),
                rankProbPsi kExtra (N - (rPre + z)) (r' - (rPre + z)) *
                  (((2 : ℝ) ^ N - (2 : ℝ) ^ r') / ((2 : ℝ) ^ N - 1))),
        Fintype.card_coe, hS_extra_card]
      have hswap :
          (∑ kExtra ∈ Finset.range (T' - M + 1),
              ((T' - M).choose kExtra : ℝ) * pE ^ kExtra * (1 - pE) ^ (T' - M - kExtra) *
                ((rankProbPsi (M - 1) N (N - 1) / 2) *
                  ∑ rPre ∈ Finset.range (min kPre (N - 1) + 1),
                    submatrixRankTheta (M - 1) N (N - 1) kPre rPre *
                    ∑ r' ∈ Finset.Icc (rPre + z) (N - 1),
                      rankProbPsi kExtra (N - (rPre + z)) (r' - (rPre + z)) *
                        (((2 : ℝ) ^ N - (2 : ℝ) ^ r') / ((2 : ℝ) ^ N - 1)))) =
            (rankProbPsi (M - 1) N (N - 1) / 2) *
              ∑ rPre ∈ Finset.range (min kPre (N - 1) + 1),
                submatrixRankTheta (M - 1) N (N - 1) kPre rPre *
                ∑ kExtra ∈ Finset.range (T' - M + 1),
                  ((T' - M).choose kExtra : ℝ) * pE ^ kExtra * (1 - pE) ^ (T' - M - kExtra) *
                  ∑ r' ∈ Finset.Icc (rPre + z) (N - 1),
                    rankProbPsi kExtra (N - (rPre + z)) (r' - (rPre + z)) *
                      (((2 : ℝ) ^ N - (2 : ℝ) ^ r') / ((2 : ℝ) ^ N - 1)) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun rPre _ ↦ Finset.sum_congr rfl fun kExtra _ ↦ ?_
        refine Finset.sum_congr rfl fun r' _ ↦ ?_
        ring
      exact hswap
    simp_rw [hPre_eq]
    rw [sum_bernoulli_by_card (α := B_slots) pE (fun kPre ↦
      (rankProbPsi (M - 1) N (N - 1) / 2) *
        ∑ rPre ∈ Finset.range (min kPre (N - 1) + 1),
          submatrixRankTheta (M - 1) N (N - 1) kPre rPre *
          ∑ kExtra ∈ Finset.range (T' - M + 1),
            ((T' - M).choose kExtra : ℝ) * pE ^ kExtra * (1 - pE) ^ (T' - M - kExtra) *
            ∑ r' ∈ Finset.Icc (rPre + z) (N - 1),
              rankProbPsi kExtra (N - (rPre + z)) (r' - (rPre + z)) *
                (((2 : ℝ) ^ N - (2 : ℝ) ^ r') / ((2 : ℝ) ^ N - 1))),
      Fintype.card_coe, hcard]
    have hM1 : M - 1 + 1 = M := by omega
    rw [hM1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun kPre _ ↦ ?_
    ring

private lemma bobDecode_matrix_prob_eq {N T T' M : ℕ} (hN : 1 ≤ N) (hNT : N ≤ T) (hTT' : T ≤ T')
    (hM : M ∈ Finset.Icc N T) {ξB : Fin T' → Bool}
    (hcard : (bobSlotSet ξB (T - 1)).card = M - 1) (ht₀ : ξB ⟨T - 1, by omega⟩ = true) :
    (Nat.card { A : Matrix (Fin T') (Fin N) (ZMod 2) // bobDecodeEvent T M ξB A } : ℝ) *
        ((2 : ℝ) ^ (T' * N))⁻¹ =
      rankProbPsi (M - 1) N (N - 1) / 2 := by
  have hNM : N ≤ M := (Finset.mem_Icc.mp hM).1
  have h0 : (∅ : Finset (Fin T')) ⊆ bobSlotSet ξB (T - 1) := Finset.empty_subset _
  have h0' : (∅ : Finset (Fin T')) ⊆
      Finset.univ \ insert ⟨T - 1, by omega⟩ (bobSlotSet ξB (T - 1)) := Finset.empty_subset _
  have hbase := cast_natCard_bobDecode_submatrix_ranks hN hNT hTT' hM hcard ht₀ h0 h0'
    (z := 0) (by decide) 0 (r' := 0) le_rfl (Nat.zero_le _)
  have heq : { A : Matrix (Fin T') (Fin N) (ZMod 2) // bobDecodeEvent T M ξB A } ≃
      { A : Matrix (Fin T') (Fin N) (ZMod 2) //
        bobDecodeEvent T M ξB A ∧
          (A.submatrix (fun i : (∅ : Finset (Fin T')) ↦ (i : Fin T')) id).rank = 0 ∧
          (A.submatrix (fun i :
            ((if (0 : ℕ) = 1 then insert ⟨T - 1, by omega⟩ (∅ : Finset (Fin T')) else ∅) ∪ ∅ :
              Finset (Fin T')) ↦ (i : Fin T')) id).rank = 0 } := by
    refine Equiv.subtypeEquivRight fun A ↦ ?_
    have hrk : (A.submatrix (fun i : (∅ : Finset (Fin T')) ↦ (i : Fin T')) id).rank = 0 := by
      rw [rank_submatrix_finset_eq_finrank_span]
      simp
    have hrk2 : (A.submatrix (fun i :
        ((if (0 : ℕ) = 1 then insert ⟨T - 1, by omega⟩ (∅ : Finset (Fin T')) else ∅) ∪ ∅ :
          Finset (Fin T')) ↦ (i : Fin T')) id).rank = 0 := by
      rw [rank_submatrix_finset_eq_finrank_span]
      simp
    exact ⟨fun h ↦ ⟨h, hrk, hrk2⟩, fun h ↦ h.1⟩
  rw [Nat.card_congr heq, hbase]
  simp only [Finset.card_empty, add_zero, tsub_zero, rankProbPsi_zero_left_zero, mul_one]
  have htheta : submatrixRankTheta (M - 1) N (N - 1) 0 0 = 1 := by
    rw [submatrixRankTheta_of_le _ _ _ (Nat.zero_le _), rankCountPhi_zero_right, mul_zero,
      pow_zero, mul_one, one_mul]
    simp only [tsub_zero]
    exact div_self (rankCountPhi_pos (by omega) (by omega)).ne'
  rw [htheta, mul_one]

/-- **Exact finite-horizon joint block asynchronization factorization**
(`Theorem 2 / Appendix D`): for $1 \le N \le T \le T'$, $M \in [N, T]$, and any nonzero state
$s \in \mathbb{F}_2^N \setminus \{0\}$,
$\mathbb{P}(\mathcal{E}_{\mathrm{B}}(T, M) \cap \{s \notin \mathrm{row}(A_{\mathrm{E}})\}) =
f_{\mathrm{B}, M}^{\mathrm{exact}}(T, M) \cdot P_{\mathrm{asy}\mid T', T, M}$. -/
theorem blockProb_bobDecodeEvent_and_notMem_eveRowSpace {N T T' M : ℕ}
    (hN : 1 ≤ N) (hNT : N ≤ T) (hTT' : T ≤ T') (pB pE : ℝ) (hM : M ∈ Finset.Icc N T)
    {s : Fin N → ZMod 2} (hs : s ≠ 0) :
    blockProb N T' pB pE {ω | bobDecodeEvent T M ω.1 ω.2.2 ∧ s ∉ eveRowSpace ω.2.1 ω.2.2} =
      bobJointRankPmf N pB T M * condAsyncProb N pE T' M := by
  classical
  have hT1 : 1 ≤ T := le_trans hN hNT
  let t₀ : Fin T' := ⟨T - 1, by omega⟩
  have hsplit_sum :
      blockProb N T' pB pE {ω | bobDecodeEvent T M ω.1 ω.2.2 ∧ s ∉ eveRowSpace ω.2.1 ω.2.2} =
        ∑ ξB : Fin T' → Bool, bernoulliPatternWeight pB ξB *
          ∑ ξE : Fin T' → Bool, bernoulliPatternWeight pE ξE *
            ((Nat.card { A : Matrix (Fin T') (Fin N) (ZMod 2) //
                bobDecodeEvent T M ξB A ∧ s ∉ eveRowSpace ξE A } : ℝ) *
              ((2 : ℝ) ^ (T' * N))⁻¹) := by
    rw [blockProb_def, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ξB _ ↦ ?_
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ξE _ ↦ ?_
    rw [← sum_indicator_const (fun A ↦ bobDecodeEvent T M ξB A ∧ s ∉ eveRowSpace ξE A)
      (((2 : ℝ) ^ (T' * N))⁻¹), Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    by_cases hA : bobDecodeEvent T M ξB A ∧ s ∉ eveRowSpace ξE A <;>
      simp [hA, blockOutcomeWeight_def, mul_assoc]
  rw [hsplit_sum]
  have hinnerB : ∀ ξB : Fin T' → Bool,
      (∑ ξE : Fin T' → Bool, bernoulliPatternWeight pE ξE *
          ((Nat.card { A : Matrix (Fin T') (Fin N) (ZMod 2) //
              bobDecodeEvent T M ξB A ∧ s ∉ eveRowSpace ξE A } : ℝ) *
            ((2 : ℝ) ^ (T' * N))⁻¹)) =
        ((Nat.card { A : Matrix (Fin T') (Fin N) (ZMod 2) // bobDecodeEvent T M ξB A } : ℝ) *
            ((2 : ℝ) ^ (T' * N))⁻¹) *
          condAsyncProb N pE T' M := by
    intro ξB
    by_cases hcond : ξB t₀ = true ∧ (bobSlotSet ξB (T - 1)).card = M - 1
    · rw [sum_eve_notMem_given_bob hN hNT hTT' pE hM hs hcond.2 hcond.1,
        bobDecode_matrix_prob_eq hN hNT hTT' hM hcond.2 hcond.1]
    · have hempty1 : ∀ ξE : Fin T' → Bool,
          IsEmpty { A : Matrix (Fin T') (Fin N) (ZMod 2) //
            bobDecodeEvent T M ξB A ∧ s ∉ eveRowSpace ξE A } := fun ξE ↦ by
        refine ⟨fun ⟨A, hA, _⟩ ↦ hcond ?_⟩
        rw [bobDecodeEvent_def, dite_eq_left_of_eq_true (eq_true ⟨hT1, hTT'⟩)] at hA
        exact ⟨hA.2.2.1, hA.1⟩
      have hempty2 :
          IsEmpty { A : Matrix (Fin T') (Fin N) (ZMod 2) // bobDecodeEvent T M ξB A } := by
        refine ⟨fun ⟨A, hA⟩ ↦ hcond ?_⟩
        rw [bobDecodeEvent_def, dite_eq_left_of_eq_true (eq_true ⟨hT1, hTT'⟩)] at hA
        exact ⟨hA.2.2.1, hA.1⟩
      have hz1 : ∀ ξE : Fin T' → Bool,
          bernoulliPatternWeight pE ξE *
            ((Nat.card { A : Matrix (Fin T') (Fin N) (ZMod 2) //
                bobDecodeEvent T M ξB A ∧ s ∉ eveRowSpace ξE A } : ℝ) *
              ((2 : ℝ) ^ (T' * N))⁻¹) = 0 := fun ξE ↦ by
        have := hempty1 ξE
        rw [Nat.card_of_isEmpty, Nat.cast_zero, zero_mul, mul_zero]
      simp_rw [hz1, Finset.sum_const_zero]
      have := hempty2
      rw [Nat.card_of_isEmpty, Nat.cast_zero, zero_mul, zero_mul]
  simp_rw [hinnerB]
  trans (∑ ξB : Fin T' → Bool, bernoulliPatternWeight pB ξB *
      ((Nat.card { A : Matrix (Fin T') (Fin N) (ZMod 2) // bobDecodeEvent T M ξB A } : ℝ) *
        ((2 : ℝ) ^ (T' * N))⁻¹)) * condAsyncProb N pE T' M
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ξB _ ↦ ?_
    ring
  · rw [← blockProb_bobEvent_eq_sum N T' pB pE (bobDecodeEvent T M),
      blockProb_bobDecodeEvent hN hNT hTT' pB pE hM]

/-- Exact finite-horizon joint block asynchronization factorization for any synchronization state
`s` of positive Hamming weight `hammingNorm s = D` ($D \ge 1$). -/
theorem blockProb_bobDecodeEvent_and_notMem_eveRowSpace_of_hammingNorm {N T T' M D : ℕ}
    (hN : 1 ≤ N) (hNT : N ≤ T) (hTT' : T ≤ T') (pB pE : ℝ) (hM : M ∈ Finset.Icc N T)
    (hD : 1 ≤ D) {s : Fin N → ZMod 2} (hs : hammingNorm s = D) :
    blockProb N T' pB pE {ω | bobDecodeEvent T M ω.1 ω.2.2 ∧ s ∉ eveRowSpace ω.2.1 ω.2.2} =
      bobJointRankPmf N pB T M * condAsyncProb N pE T' M :=
  blockProb_bobDecodeEvent_and_notMem_eveRowSpace hN hNT hTT' pB pE hM
    (hammingNorm_pos_iff.mp (hs.symm ▸ hD))

/-- Conditional asynchronization probability identity (`\label{eq:theorem_Pasy_cond_exact_G}`):
for $1 \le N \le T \le T'$, $M \in [N, T]$, $P_{\mathrm{B}} \in (0, 1)$, and nonzero $s$,
$\mathbb{P}(s \notin \mathrm{row}(A_{\mathrm{E}}) \mid \mathcal{E}_{\mathrm{B}}(T, M)) =
P_{\mathrm{asy}\mid T', T, M}$. -/
theorem condProb_notMem_eveRowSpace_eq_condAsyncProb {N T T' M : ℕ}
    (hN : 1 ≤ N) (hNT : N ≤ T) (hTT' : T ≤ T') {pB : ℝ} (hpB : pB ∈ Set.Ioo 0 1)
    (pE : ℝ) (hM : M ∈ Finset.Icc N T) {s : Fin N → ZMod 2} (hs : s ≠ 0) :
    blockProb N T' pB pE
        {ω | bobDecodeEvent T M ω.1 ω.2.2 ∧ s ∉ eveRowSpace ω.2.1 ω.2.2} /
      blockProb N T' pB pE {ω | bobDecodeEvent T M ω.1 ω.2.2} =
      condAsyncProb N pE T' M := by
  have hM_mem := Finset.mem_Icc.mp hM
  have hpos : 0 < bobJointRankPmf N pB T M :=
    bobJointRankPmf_pos hN hM_mem.1 hM_mem.2 hpB
  rw [blockProb_bobDecodeEvent_and_notMem_eveRowSpace hN hNT hTT' pB pE hM hs,
    blockProb_bobDecodeEvent hN hNT hTT' pB pE hM, mul_div_cancel_left₀ _ hpos.ne']

/-- Uniqueness of the first full-rank decoding indices $(T, M)$ across $T \in [N, T']$ and
$M \in [N, T]$: Bob's decoding events `bobDecodeEvent T M ξB A` are pairwise disjoint. -/
theorem bobDecodeEvent_eq_of_and {N T' T₁ T₂ M₁ M₂ : ℕ} (hN : 1 ≤ N)
    (hT₁ : T₁ ∈ Finset.Icc N T') (hM₁ : M₁ ∈ Finset.Icc N T₁)
    (hT₂ : T₂ ∈ Finset.Icc N T') (hM₂ : M₂ ∈ Finset.Icc N T₂)
    {ξB : Fin T' → Bool} {A : Matrix (Fin T') (Fin N) (ZMod 2)}
    (h₁ : bobDecodeEvent T₁ M₁ ξB A) (h₂ : bobDecodeEvent T₂ M₂ ξB A) :
    T₁ = T₂ ∧ M₁ = M₂ := by
  have hT₁_mem := Finset.mem_Icc.mp hT₁
  have hlt_absurd : ∀ {Ta Tb Ma Mb : ℕ},
      Ta ∈ Finset.Icc N T' → Tb ∈ Finset.Icc N T' → Ta < Tb →
      bobDecodeEvent Ta Ma ξB A → bobDecodeEvent Tb Mb ξB A → False := by
    intro Ta Tb Ma Mb hTa hTb hlt ha hb
    have hTa_mem := Finset.mem_Icc.mp hTa
    have hTb_mem := Finset.mem_Icc.mp hTb
    have hTa1 : 1 ≤ Ta := le_trans hN hTa_mem.1
    have hTb1 : 1 ≤ Tb := le_trans hN hTb_mem.1
    rw [bobDecodeEvent_def, dite_eq_left_of_eq_true (eq_true ⟨hTa1, hTa_mem.2⟩)] at ha
    rw [bobDecodeEvent_def, dite_eq_left_of_eq_true (eq_true ⟨hTb1, hTb_mem.2⟩)] at hb
    let t₀ : Fin T' := ⟨Ta - 1, by omega⟩
    have ht₀_lt : (t₀ : ℕ) < Tb - 1 := by
      simp only [t₀]
      omega
    have hsub : insert t₀ (bobSlotSet ξB (Ta - 1)) ⊆ bobSlotSet ξB (Tb - 1) := by
      intro i hi
      simp only [Finset.mem_insert, mem_bobSlotSet] at hi ⊢
      rcases hi with rfl | ⟨hi_lt, hi_xi⟩
      · exact ⟨ht₀_lt, ha.2.2.1⟩
      · exact ⟨lt_trans hi_lt (by omega), hi_xi⟩
    have hnot :
        A t₀ ∉ Submodule.span (ZMod 2) (A.row '' (bobSlotSet ξB (Ta - 1) : Set (Fin T'))) := by
      intro hmem
      apply ha.2.2.2
      rw [bobRowSpace_def, range_submatrix_finset_eq_span]
      exact hmem
    have hrk_ins :
        (A.submatrix (fun i : (insert t₀ (bobSlotSet ξB (Ta - 1)) : Finset (Fin T')) ↦
            (i : Fin T')) id).rank = N := by
      rw [rank_submatrix_finset_eq_finrank_span, Finset.coe_insert, Set.image_insert_eq]
      change Module.finrank (ZMod 2)
        (Submodule.span (ZMod 2) (insert (A t₀) (A.row '' (bobSlotSet ξB (Ta - 1) : Set _)))) = N
      rw [finrank_span_insert_of_notMem hnot, ← rank_submatrix_finset_eq_finrank_span, ha.2.1]
      omega
    have hle := rank_submatrix_mono hsub A
    rw [hrk_ins, hb.2.1] at hle
    omega
  have hTeq : T₁ = T₂ := by
    rcases lt_trichotomy T₁ T₂ with hlt | rfl | hgt
    · exact False.elim (hlt_absurd hT₁ hT₂ hlt h₁ h₂)
    · rfl
    · exact False.elim (hlt_absurd hT₂ hT₁ hgt h₂ h₁)
  subst hTeq
  refine ⟨rfl, ?_⟩
  have hM₁_mem := Finset.mem_Icc.mp hM₁
  have hM₂_mem := Finset.mem_Icc.mp hM₂
  have hT₁1 : 1 ≤ T₁ := le_trans hN hT₁_mem.1
  rw [bobDecodeEvent_def, dite_eq_left_of_eq_true (eq_true ⟨hT₁1, hT₁_mem.2⟩)] at h₁ h₂
  have hceq : M₁ - 1 = M₂ - 1 := h₁.1.symm.trans h₂.1
  omega

/-- Finite-horizon block asynchronization decomposition over all full-rank decoding indices
$T \in [N, T']$ and $M \in [N, T]$:
$\mathbb{P}((\exists T \in [N, T'], \exists M \in [N, T], \mathcal{E}_{\mathrm{B}}(T, M)) \cap
\{s \notin \mathrm{row}(A_{\mathrm{E}})\}) =
\sum_{T=N}^{T'} \sum_{M=N}^{T} f_{\mathrm{B}, M}^{\mathrm{exact}}(T, M)
P_{\mathrm{asy}\mid T', T, M}$. -/
theorem blockProb_exists_bobDecodeEvent_and_notMem_eveRowSpace {N T' : ℕ}
    (hN : 1 ≤ N) (pB pE : ℝ) {s : Fin N → ZMod 2} (hs : s ≠ 0) :
    blockProb N T' pB pE
        {ω | (∃ T ∈ Finset.Icc N T', ∃ M ∈ Finset.Icc N T,
          bobDecodeEvent T M ω.1 ω.2.2) ∧ s ∉ eveRowSpace ω.2.1 ω.2.2} =
      ∑ T ∈ Finset.Icc N T', ∑ M ∈ Finset.Icc N T,
        bobJointRankPmf N pB T M * condAsyncProb N pE T' M := by
  classical
  let E_all : Set ((Fin T' → Bool) × (Fin T' → Bool) × Matrix (Fin T') (Fin N) (ZMod 2)) :=
    {ω | (∃ T ∈ Finset.Icc N T', ∃ M ∈ Finset.Icc N T,
      bobDecodeEvent T M ω.1 ω.2.2) ∧ s ∉ eveRowSpace ω.2.1 ω.2.2}
  let E_tm (T M : ℕ) :
      Set ((Fin T' → Bool) × (Fin T' → Bool) × Matrix (Fin T') (Fin N) (ZMod 2)) :=
    {ω | bobDecodeEvent T M ω.1 ω.2.2 ∧ s ∉ eveRowSpace ω.2.1 ω.2.2}
  have hpoint :
      ∀ ω : (Fin T' → Bool) × (Fin T' → Bool) × Matrix (Fin T') (Fin N) (ZMod 2),
        E_all.indicator (blockOutcomeWeight N T' pB pE) ω =
          ∑ T ∈ Finset.Icc N T', ∑ M ∈ Finset.Icc N T,
            (E_tm T M).indicator (blockOutcomeWeight N T' pB pE) ω := by
    intro ω
    by_cases hω : ω ∈ E_all
    · have hω' := hω
      dsimp only [E_all, Set.mem_ofPred_eq] at hω'
      rcases hω' with ⟨⟨T₀, hT₀, M₀, hM₀, hdec₀⟩, hns⟩
      have hmem₀ : ω ∈ E_tm T₀ M₀ := ⟨hdec₀, hns⟩
      rw [Set.indicator_of_mem hω, Finset.sum_eq_single T₀]
      · rw [Finset.sum_eq_single M₀]
        · exact (Set.indicator_of_mem hmem₀ _).symm
        · intro M hM hne
          refine Set.indicator_of_notMem (fun hm ↦ ?_) _
          dsimp only [E_tm, Set.mem_ofPred_eq] at hm
          exact hne ((bobDecodeEvent_eq_of_and hN hT₀ hM₀ hT₀ hM hdec₀ hm.1).2.symm)
        · intro hnot
          exact False.elim (hnot hM₀)
      · intro T hT hneT
        refine Finset.sum_eq_zero fun M hM ↦ ?_
        refine Set.indicator_of_notMem (fun hm ↦ ?_) _
        dsimp only [E_tm, Set.mem_ofPred_eq] at hm
        exact hneT ((bobDecodeEvent_eq_of_and hN hT₀ hM₀ hT hM hdec₀ hm.1).1.symm)
      · intro hnot
        exact False.elim (hnot hT₀)
    · rw [Set.indicator_of_notMem hω]
      symm
      refine Finset.sum_eq_zero fun T hT ↦ Finset.sum_eq_zero fun M hM ↦ ?_
      refine Set.indicator_of_notMem (fun hm ↦ hω ?_) _
      dsimp only [E_tm, Set.mem_ofPred_eq] at hm
      exact ⟨⟨T, hT, M, hM, hm.1⟩, hm.2⟩
  change blockProb N T' pB pE E_all = _
  rw [blockProb_def]
  simp_rw [hpoint]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun M hM ↦ ?_
  have hT_mem := Finset.mem_Icc.mp hT
  rw [← blockProb_def N T' pB pE (E_tm T M),
    blockProb_bobDecodeEvent_and_notMem_eveRowSpace hN hT_mem.1 hT_mem.2 pB pE hM hs]

end ExactAsynchronizationDerivation

end Papers.arxiv_2607_24578

end
