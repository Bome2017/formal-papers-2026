module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Jiao, Miaomiao Ren, "The finite basis
   problem for matrix semirings $\mathbf{M}_n(S_7)$", arXiv:2607.09677,
   https://arxiv.org/abs/2607.09677v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_09677.Defs
public import Papers.arxiv_2607_09677.BooleanMatrixWalks

/-!
# Matrix Semiring Embedding Theorem and Ascending Variety Chain (`arXiv:2607.09677`, Section 2)

This module formalizes the second half of Section 2 (*"Two theorems on matrix semirings"*) of
Jun Jiao and Miaomiao Ren, *"The finite basis problem for matrix semirings $\mathbf{M}_n(S_7)$"*
(`arXiv:2607.09677v2`), under standard Lean axioms:

- **Theorem 2.5** (`\label{thm1}`, `embeddingTheorem`): for every ai-semiring `S` and every
  integer `n ≥ 2`, `Matrix (Fin n) (Fin n) S` embeds into `Matrix (Fin (n + 1)) (Fin (n + 1)) S`
  via `Matrix.embedSucc`;
- **Corollary 2.6** (`\label{coro26052420}`, `variety_matrix_chain`): for every ai-semiring `S`,
  $\mathsf{V}(S) \subseteq \mathsf{V}(\mathbf{M}_2(S))$ and
  $\mathsf{V}(\mathbf{M}_n(S)) \subseteq \mathsf{V}(\mathbf{M}_{n+1}(S))$ for all $n \ge 2$;
- **Proposition 2.7** (`\label{prop:chain}`, `variety_matrix_D2_strict_chain`): over the
  two-element distributive-lattice ai-semiring `D2`, the varieties form an infinite strictly
  ascending chain
  $\mathsf{V}(D_2) \subset \mathsf{V}(\mathbf{M}_2(D_2)) \subset \cdots \subset
  \mathsf{V}(\mathbf{M}_n(D_2)) \subset \mathsf{V}(\mathbf{M}_{n+1}(D_2)) \subset \cdots$,
  witnessed by the identity $x^{(n-1)^2 + 1} \approx x^{(n-1)^2 + 1 + [n]}$ and the
  $(n + 1) \times (n + 1)$ Wielandt witness matrix `wielandtMat n`.
-/

public section

universe u

open FirstOrder FirstOrder.Language
open scoped AddIdempMatrix

namespace Papers.arxiv_2607_09677

/-! ### Theorem 2.5 and Corollary 2.6 -/

/-- `Matrix.embedSucc` is injective for every `n ≠ 0` and ai-semiring `S`. -/
theorem matrixEmbedSucc_injective (n : ℕ) [NeZero n] (S : Type*) [AddIdempSemiring S] :
    Function.Injective (Matrix.embedSucc (n := n) (S := S)) :=
  (Matrix.embedSucc (n := n) (S := S)).injective

/-- `Matrix.embedSucc` preserves matrix addition. -/
theorem matrixEmbedSucc_add (n : ℕ) [NeZero n] {S : Type*} [AddIdempSemiring S]
    (A B : Matrix (Fin n) (Fin n) S) :
    Matrix.embedSucc (A + B) = Matrix.embedSucc A + Matrix.embedSucc B :=
  Matrix.ext fun _ _ ↦ rfl

/-- `Matrix.embedSucc` preserves matrix multiplication. -/
theorem matrixEmbedSucc_mul (n : ℕ) [NeZero n] {S : Type*} [AddIdempSemiring S]
    (A B : Matrix (Fin n) (Fin n) S) :
    Matrix.embedSucc (A * B) = Matrix.embedSucc A * Matrix.embedSucc B := by
  have hmap := (Matrix.embedSucc (n := n) (S := S)).map_fun addIdempMulFunc ![A, B]
  simpa only [AddIdempSemiring.CompatibleAddIdempSemiring.funMap_mul, Function.comp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] using hmap

/-- **Theorem 2.5**: For every ai-semiring `S` and integer `n ≥ 2`, the matrix
semiring `Matrix (Fin n) (Fin n) S` embeds into `Matrix (Fin (n + 1)) (Fin (n + 1)) S`. -/
theorem embeddingTheorem (S : Type*) [AddIdempSemiring S] (n : ℕ) (hn : 2 ≤ n) :
    let _ : NeZero n := ⟨by omega⟩
    ∃ φ : Matrix (Fin n) (Fin n) S → Matrix (Fin (n + 1)) (Fin (n + 1)) S,
      Function.Injective φ ∧ (∀ A B, φ (A + B) = φ A + φ B) ∧
      (∀ A B, φ (A * B) = φ A * φ B) := by
  dsimp only; let _ : NeZero n := ⟨by omega⟩
  exact ⟨Matrix.embedSucc, matrixEmbedSucc_injective n S,
    matrixEmbedSucc_add n, matrixEmbedSucc_mul n⟩

/-- **Corollary 2.6**: For every ai-semiring `S`,
$\mathsf{V}(S) \subseteq \mathsf{V}(\mathbf{M}_2(S))$ and
$\mathsf{V}(\mathbf{M}_n(S)) \subseteq \mathsf{V}(\mathbf{M}_{n+1}(S))$ for all $n \ge 2$. -/
theorem variety_matrix_chain (S : Type u) [AddIdempSemiring S] :
    AddIdempSemiring.variety S ⊆ AddIdempSemiring.variety (Matrix (Fin 2) (Fin 2) S) ∧
    ∀ (n : ℕ) (hn : 2 ≤ n),
      let _ : NeZero n := ⟨by omega⟩
      AddIdempSemiring.variety (Matrix (Fin n) (Fin n) S) ⊆
        AddIdempSemiring.variety (Matrix (Fin (n + 1)) (Fin (n + 1)) S) := by
  refine ⟨AddIdempSemiring.variety_subset_matrix_fin 2 S, fun n hn ↦ ?_⟩
  dsimp only; let _ : NeZero n := ⟨by omega⟩
  exact AddIdempSemiring.variety_matrix_succ_subset n S

/-! ### Strongly Connected Periodicity and Walk Contraction Modulo `[n]` -/

private lemma scc_period_periodic {n : ℕ}
    (A : Matrix (Fin n) (Fin n) AddIdempSemiring.D2) (S : Finset (Fin n))
    {u₀ : Fin n} (hu₀ : u₀ ∈ S)
    (hsc : ∀ x ∈ S, ∀ y ∈ S, ∃ L w, IsWalk A L x y w ∧ ∀ z ∈ w, z ∈ S)
    (hcyc0 : ∃ c ≥ 1, ∃ w, IsWalk A c u₀ u₀ w ∧ ∀ z ∈ w, z ∈ S) :
    ∃ g : ℕ, 1 ≤ g ∧ g ≤ S.card ∧
      ∀ (u v : Fin n), u ∈ S → v ∈ S →
        ∀ (t₁ t₂ : ℕ), (S.card - 1) ^ 2 + 1 ≤ t₂ → t₁ % g = t₂ % g →
          (∃ w, IsWalk A t₁ u v w ∧ ∀ z ∈ w, z ∈ S) →
          (∃ w, IsWalk A t₂ u v w ∧ ∀ z ∈ w, z ∈ S) := by
  classical
  let GcdGen : ℕ → Prop := fun d ↦ 1 ≤ d ∧ ∃ T, ∀ m ≥ T, d ∣ m →
    ∃ wc, IsWalk A m u₀ u₀ wc ∧ ∀ z ∈ wc, z ∈ S
  have hexG : ∃ d, GcdGen d := by
    obtain ⟨c, hc1, wc, hwc, hwcS⟩ := hcyc0
    refine ⟨c, hc1, c, fun m _ ⟨q, hq⟩ ↦ ?_⟩
    obtain ⟨wq, hwq, hwq_mem⟩ := isWalk_repeatClosed hwc q
    rw [mul_comm, ← hq] at hwq; exact ⟨wq, hwq, fun z hz ↦ hwcS z (hwq_mem z hz)⟩
  let g := Nat.find hexG
  obtain ⟨hg1, T_g, hTg⟩ := Nat.find_spec hexG
  have hg_dvd_closed : ∀ c ≥ 1, (∃ wc, IsWalk A c u₀ u₀ wc ∧ ∀ z ∈ wc, z ∈ S) → g ∣ c := by
    intro c hc1 ⟨wc, hwc, hwcS⟩
    have hc_gen : ∀ m ≥ c, c ∣ m → ∃ wm, IsWalk A m u₀ u₀ wm ∧ ∀ z ∈ wm, z ∈ S := by
      rintro m _ ⟨q, hq⟩; obtain ⟨wq, hwq, hwq_mem⟩ := isWalk_repeatClosed hwc q
      rw [mul_comm, ← hq] at hwq; exact ⟨wq, hwq, fun z hz ↦ hwcS z (hwq_mem z hz)⟩
    obtain ⟨Td, hTd⟩ := g_gen_gcd hg1 hc1 T_g hTg c hc_gen
    have hd1 : 1 ≤ Nat.gcd g c := Nat.gcd_pos_of_pos_left c hg1
    have hg_le : g ≤ Nat.gcd g c := by
      by_contra hlt; push Not at hlt; exact Nat.find_min hexG hlt ⟨hd1, Td, hTd⟩
    have hd_eq : g = Nat.gcd g c := le_antisymm hg_le (Nat.le_of_dvd hg1 (Nat.gcd_dvd_left g c))
    rw [hd_eq]; exact Nat.gcd_dvd_right g c
  have hex_min_cyc : ∃ c : ℕ, 1 ≤ c ∧ ∃ (v : Fin n) (wc : List (Fin n)),
      IsWalk A c v v wc ∧ ∀ z ∈ wc, z ∈ S := by
    obtain ⟨c, hc1, wc, hwc, hwcS⟩ := hcyc0; exact ⟨c, hc1, u₀, wc, hwc, hwcS⟩
  let cmin := Nat.find hex_min_cyc
  obtain ⟨hcmin1, v_m, wcm, hwcm, hwcmS⟩ := Nat.find_spec hex_min_cyc
  have hwcm_tail_nd : wcm.tail.Nodup := by
    rw [List.nodup_iff_injective_getElem]; intro s₁ s₂ heq; by_contra hne
    have hlen := isWalk_length hwcm
    have hlen_tail : wcm.tail.length = cmin := by rw [List.length_tail, hlen]; omega
    have hs1 : s₁.1 < cmin := hlen_tail ▸ s₁.isLt
    have hs2 : s₂.1 < cmin := hlen_tail ▸ s₂.isLt
    have hget : ∀ (s : ℕ) (hs : s < wcm.tail.length),
        wcm.tail[s]'hs = wcm[s + 1]'(by rw [List.length_tail, hlen] at hs; omega) := by
      intro s hs; rw [List.getElem_tail]
    dsimp only at heq; rw [hget s₁.1 s₁.isLt, hget s₂.1 s₂.isLt] at heq
    rcases lt_trichotomy s₁ s₂ with hlt | rfl | hgt
    · have hlt' : s₁.1 + 1 ≤ s₂.1 + 1 := by omega
      have hsub := isWalk_subwalk hwcm (s₁.1 + 1) (s₂.1 + 1) hlt' (by omega)
      rw [show s₂.1 + 1 - (s₁.1 + 1) = s₂.1 - s₁.1 by omega, ← heq] at hsub
      exact Nat.find_min hex_min_cyc (m := s₂.1 - s₁.1) (by omega)
        ⟨by omega, _, _, hsub, fun x hx ↦ hwcmS x (List.mem_of_mem_drop (List.mem_of_mem_take hx))⟩
    · exact hne rfl
    · have hlt' : s₂.1 + 1 ≤ s₁.1 + 1 := by omega
      have hsub := isWalk_subwalk hwcm (s₂.1 + 1) (s₁.1 + 1) hlt' (by omega)
      rw [show s₁.1 + 1 - (s₂.1 + 1) = s₁.1 - s₂.1 by omega, heq] at hsub
      exact Nat.find_min hex_min_cyc (m := s₁.1 - s₂.1) (by omega)
        ⟨by omega, _, _, hsub, fun x hx ↦ hwcmS x (List.mem_of_mem_drop (List.mem_of_mem_take hx))⟩
  have hcmin_le_S : cmin ≤ S.card := by
    have hc := Finset.card_le_card
      (fun x hx ↦ hwcmS x (List.mem_of_mem_tail (List.mem_toFinset.mp hx)))
    rw [List.toFinset_card_of_nodup hwcm_tail_nd, List.length_tail,
      isWalk_length hwcm] at hc
    omega
  have hg_dvd_any : ∀ c ≥ 1, ∀ v ∈ S, (∃ wc, IsWalk A c v v wc ∧ ∀ z ∈ wc, z ∈ S) → g ∣ c := by
    intro c hc1 v hv ⟨wc, hwc, hwcS⟩
    obtain ⟨L1, w1, hw1, hw1S⟩ := hsc u₀ hu₀ v hv
    obtain ⟨L2, w2, hw2, hw2S⟩ := hsc v hv u₀ hu₀
    have hbase := isWalk_append hw1 hw2
    have hlong := isWalk_append (isWalk_append hw1 hwc) hw2
    have h1 := hg_dvd_closed (L1 + c + L2) (by omega)
      ⟨_, hlong, isWalk_mem_append (isWalk_mem_append hw1S hwcS) hw2S⟩
    by_cases hL0 : L1 + L2 = 0
    · simpa [show L1 = 0 by omega, show L2 = 0 by omega] using h1
    · have h0 := hg_dvd_closed (L1 + L2) (by omega)
        ⟨_, hbase, isWalk_mem_append hw1S hw2S⟩
      rw [show L1 + c + L2 = (L1 + L2) + c by omega] at h1
      exact (Nat.dvd_add_right h0).mp h1
  have hg_dvd_cmin : g ∣ cmin :=
    hg_dvd_any cmin hcmin1 v_m (hwcmS v_m (isWalk_mem_zero hwcm)) ⟨wcm, hwcm, hwcmS⟩
  have hg_le_S : g ≤ S.card := le_trans (Nat.le_of_dvd hcmin1 hg_dvd_cmin) hcmin_le_S
  have hsame_mod : ∀ u ∈ S, ∀ v ∈ S, ∀ a b,
      (∃ wa, IsWalk A a u v wa ∧ ∀ z ∈ wa, z ∈ S) →
      (∃ wb, IsWalk A b u v wb ∧ ∀ z ∈ wb, z ∈ S) → a % g = b % g := by
    intro u hu v hv a b ⟨wa, hwa, hwaS⟩ ⟨wb, hwb, hwbS⟩
    obtain ⟨Lr, wr, hwr, hwrS⟩ := hsc v hv u hu
    have ha_cl := isWalk_append hwa hwr; have hb_cl := isWalk_append hwb hwr
    by_cases hab0 : a = 0 ∧ b = 0
    · rw [hab0.1, hab0.2]
    · have hmod_add : (a + Lr) % g = (b + Lr) % g := by
        have hda : g ∣ (a + Lr) := by
          by_cases h0 : a + Lr = 0; · rw [h0]; exact dvd_zero g
          · exact hg_dvd_any (a + Lr) (by omega) u hu ⟨_, ha_cl, isWalk_mem_append hwaS hwrS⟩
        have hdb : g ∣ (b + Lr) := by
          by_cases h0 : b + Lr = 0; · rw [h0]; exact dvd_zero g
          · exact hg_dvd_any (b + Lr) (by omega) u hu ⟨_, hb_cl, isWalk_mem_append hwbS hwrS⟩
        rw [Nat.dvd_iff_mod_eq_zero.mp hda, Nat.dvd_iff_mod_eq_zero.mp hdb]
      rcases le_total a b with hle | hle
      · have hdvd_diff : g ∣ ((b + Lr) - (a + Lr)) :=
          (Nat.modEq_iff_dvd' (by omega)).mp hmod_add
        rw [show (b + Lr) - (a + Lr) = b - a by omega] at hdvd_diff
        exact (Nat.modEq_iff_dvd' hle).mpr hdvd_diff
      · have hdvd_diff : g ∣ ((a + Lr) - (b + Lr)) :=
          (Nat.modEq_iff_dvd' (by omega)).mp hmod_add.symm
        rw [show (a + Lr) - (b + Lr) = a - b by omega] at hdvd_diff
        exact ((Nat.modEq_iff_dvd' hle).mpr hdvd_diff).symm
  refine ⟨g, hg1, hg_le_S, fun u v hu hv t₁ t₂ ht₂ hmod hw1 ↦ ?_⟩
  obtain ⟨wa, hwa, hwaS⟩ := hw1
  obtain ⟨L_um, w_um_raw, hw_um_raw, hw_umS⟩ := hsc u hu v_m (hwcmS v_m (isWalk_mem_zero hwcm))
  obtain ⟨d_um, pum, hd_um, hpum, hpumS⟩ := exists_simple_isWalk A S L_um hw_um_raw hw_umS
  obtain ⟨L_mv, w_mv_raw, hw_mv_raw, hw_mvS⟩ := hsc v_m (hwcmS v_m (isWalk_mem_zero hwcm)) v hv
  obtain ⟨d_mv, pmv, hd_mv, hpmv, hpmvS⟩ := exists_simple_isWalk A S L_mv hw_mv_raw hw_mvS
  obtain ⟨L_u0, w_u0_raw, hw_u0_raw, hw_u0S⟩ := hsc u hu u₀ hu₀
  obtain ⟨d_u0, pu0, hd_u0, hpu0, hpu0S⟩ := exists_simple_isWalk A S L_u0 hw_u0_raw hw_u0S
  obtain ⟨L_0v, w_0v_raw, hw_0v_raw, hw_0vS⟩ := hsc u₀ hu₀ v hv
  obtain ⟨d_0v, p0v, hd_0v, hp0v, hp0vS⟩ := exists_simple_isWalk A S L_0v hw_0v_raw hw_0vS
  obtain ⟨L_m0, w_m0_raw, hw_m0_raw, hw_m0S⟩ := hsc v_m (hwcmS v_m (isWalk_mem_zero hwcm)) u₀ hu₀
  obtain ⟨d_m0, pm0, hd_m0, hpm0, hpm0S⟩ := exists_simple_isWalk A S L_m0 hw_m0_raw hw_m0S
  by_cases hSc1 : S.card ≤ 1
  · have hu_vm : u = v_m := Finset.card_le_one.mp hSc1 u hu v_m (hwcmS v_m (isWalk_mem_zero hwcm))
    have hv_vm : v = v_m := Finset.card_le_one.mp hSc1 v hv v_m (hwcmS v_m (isWalk_mem_zero hwcm))
    have hc1 : cmin = 1 := by omega
    obtain ⟨wb, hwb, hwbS⟩ := isWalk_repeatClosed hwcm t₂
    have hc1' : Nat.find hex_min_cyc = 1 := hc1
    rw [hc1', Nat.mul_one] at hwb
    subst hu_vm; subst hv_vm
    exact ⟨wb, hwb, fun z hz ↦ hwcmS z (hwbS z hz)⟩
  · have hSc2 : 2 ≤ S.card := by omega
    let K := (Nat.max T_g 1 + 3 * S.card) * g
    have hK_ge : T_g + 3 * S.card ≤ K := by
      have : T_g + 3 * S.card ≤ Nat.max T_g 1 + 3 * S.card :=
        Nat.add_le_add_right (le_max_left _ _) _
      exact le_trans this (Nat.le_mul_of_pos_right _ hg1)
    have hKc_ge : T_g + 3 * S.card ≤ K * cmin :=
      le_trans hK_ge (Nat.le_mul_of_pos_right K hcmin1)
    obtain ⟨wK, hwK, hwKS⟩ := hTg (K * cmin) (by omega)
      (dvd_mul_of_dvd_left (dvd_mul_left g _) cmin)
    have hpump_cmin : ∃ wb_big, IsWalk A (t₂ + K * cmin) u v wb_big ∧ ∀ z ∈ wb_big, z ∈ S := by
      have hvia0 := isWalk_append (isWalk_append hpu0 hwK) hp0v
      have hvia0S := isWalk_mem_append (isWalk_mem_append hpu0S hwKS) hp0vS
      have hmod_via0 : (d_u0 + K * cmin + d_0v) % g = t₁ % g :=
        hsame_mod u hu v hv _ _ ⟨_, hvia0, hvia0S⟩ ⟨wa, hwa, hwaS⟩
      have hmod_b : (d_u0 + K * cmin + d_0v) % g = (t₂ + K * cmin) % g := by
        rw [hmod_via0, hmod, Nat.add_mod,
          Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_left (dvd_mul_left g _) cmin),
          Nat.add_zero, Nat.mod_mod]
      have hrem_ge : T_g ≤ t₂ + K * cmin - (d_u0 + d_0v) := by omega
      have hdvd_rem : g ∣ (t₂ + K * cmin - (d_u0 + d_0v)) := by
        have hadd_k : (d_u0 + K * cmin + d_0v) % g = (d_u0 + d_0v) % g := by
          rw [show d_u0 + K * cmin + d_0v = (d_u0 + d_0v) + K * cmin by omega, Nat.add_mod,
            Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_left (dvd_mul_left g _) cmin),
            Nat.add_zero, Nat.mod_mod]
        rw [hadd_k] at hmod_b
        exact (Nat.modEq_iff_dvd' (by omega)).mp hmod_b
      obtain ⟨wrem, hwrem, hwremS⟩ := hTg _ hrem_ge hdvd_rem
      have hres := isWalk_append (isWalk_append hpu0 hwrem) hp0v
      rw [show d_u0 + (t₂ + K * cmin - (d_u0 + d_0v)) + d_0v = t₂ + K * cmin by omega] at hres
      exact ⟨_, hres, isWalk_mem_append (isWalk_mem_append hpu0S hwremS) hp0vS⟩
    by_cases hper_ok : (S.card - 1) * cmin ≤ t₂ - d_um
    · have hvia_m0 := isWalk_append (isWalk_append hpm0 hwK) hp0v
      have hvia_m0S := isWalk_mem_append (isWalk_mem_append hpm0S hwKS) hp0vS
      have hd_um_le_b : d_um ≤ t₂ := by zify [show 1 ≤ S.card by omega] at ht₂ hd_um ⊢; nlinarith
      have hmod_m0 : (d_m0 + K * cmin + d_0v) % g = ((t₂ - d_um) + K * cmin) % g := by
        have h1 := hsame_mod v_m (hwcmS v_m (isWalk_mem_zero hwcm)) v hv _ _
          ⟨_, hvia_m0, hvia_m0S⟩ ⟨_, hpmv, hpmvS⟩
        have h2 := hsame_mod u hu v hv _ _ ⟨wa, hwa, hwaS⟩
          ⟨_, isWalk_append hpum hpmv, isWalk_mem_append hpumS hpmvS⟩
        have h3 : (d_um + d_mv) % g = (d_um + ((t₂ - d_um) + K * cmin)) % g := by
          rw [← h2, hmod,
            show d_um + ((t₂ - d_um) + K * cmin) = t₂ + K * cmin by omega, Nat.add_mod,
            Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_left (dvd_mul_left g _) cmin),
            Nat.add_zero, Nat.mod_mod]
        rw [h1]
        rcases le_total d_mv ((t₂ - d_um) + K * cmin) with hle | hle
        · have hd := (Nat.modEq_iff_dvd' (by omega)).mp h3
          rw [show d_um + ((t₂ - d_um) + K * cmin) - (d_um + d_mv) =
            ((t₂ - d_um) + K * cmin) - d_mv by omega] at hd
          exact (Nat.modEq_iff_dvd' hle).mpr hd
        · have hd := (Nat.modEq_iff_dvd' (by omega)).mp h3.symm
          rw [show d_um + d_mv - (d_um + ((t₂ - d_um) + K * cmin)) =
            d_mv - ((t₂ - d_um) + K * cmin) by omega] at hd
          exact ((Nat.modEq_iff_dvd' hle).mpr hd).symm
      have hge_m0 : d_m0 + d_0v ≤ (t₂ - d_um) + K * cmin := by omega
      have hrem_ge2 : T_g ≤ (t₂ - d_um) + K * cmin - (d_m0 + d_0v) := by omega
      have hdvd_rem2 : g ∣ ((t₂ - d_um) + K * cmin - (d_m0 + d_0v)) := by
        have hadd_k : (d_m0 + K * cmin + d_0v) % g = (d_m0 + d_0v) % g := by
          rw [show d_m0 + K * cmin + d_0v = (d_m0 + d_0v) + K * cmin by omega, Nat.add_mod,
            Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_left (dvd_mul_left g _) cmin),
            Nat.add_zero, Nat.mod_mod]
        rw [hadd_k] at hmod_m0
        exact (Nat.modEq_iff_dvd' hge_m0).mp hmod_m0
      obtain ⟨wrem2, hwrem2, hwrem2S⟩ := hTg _ hrem_ge2 hdvd_rem2
      have hsuf_big := isWalk_append (isWalk_append hpm0 hwrem2) hp0v
      rw [show d_m0 + ((t₂ - d_um) + K * cmin - (d_m0 + d_0v)) + d_0v =
        (t₂ - d_um) + K * cmin by omega] at hsuf_big
      obtain ⟨wsuf, hwsuf, hwsufS⟩ := (reachSet_periodic A S
        (hwcmS v_m (isWalk_mem_zero hwcm)) hwcm hwcmS (t₂ - d_um) K hper_ok v).mp
        ⟨_, hsuf_big, isWalk_mem_append (isWalk_mem_append hpm0S hwrem2S) hp0vS⟩
      have hfinal := isWalk_append hpum hwsuf
      rw [show d_um + (t₂ - d_um) = t₂ by omega] at hfinal
      exact ⟨_, hfinal, isWalk_mem_append hpumS hwsufS⟩
    · have hcmin_ge_sub1 : S.card - 1 ≤ cmin := by
        by_contra hlt; push Not at hlt
        have h1 : (S.card - 1) * cmin ≤ (S.card - 1) * (S.card - 2) :=
          Nat.mul_le_mul_left _ (by omega)
        have h2 : (S.card - 1) * (S.card - 2) + (S.card - 1) = (S.card - 1) ^ 2 := by
          zify [show 1 ≤ S.card by omega, show 2 ≤ S.card by omega]; ring
        omega
      have hex_simple_len : ∀ {L'} {w : List (Fin n)} (hw : IsWalk A L' u v w), (∀ z ∈ w, z ∈ S) →
          ¬ w.Nodup →
          ∃ (x y : ℕ) (hxy : x < y) (hy : y ≤ L')
            (hveq : w[x]'(by have := isWalk_length hw; omega) =
              w[y]'(by have := isWalk_length hw; omega)),
            cmin ≤ y - x ∧ y - x ≤ S.card ∧
            ((w.drop x).take (y - x + 1)).tail.Nodup ∧
            IsWalk A (y - x) (w[x]'(by have := isWalk_length hw; omega))
              (w[x]'(by have := isWalk_length hw; omega)) ((w.drop x).take (y - x + 1)) := by
        intro L' w hw hwS hnd
        obtain ⟨x, y, hxy, hy, hveq, htail_nd, hsub⟩ := exists_simple_cycle_in_walk hw hnd
        refine ⟨x, y, hxy, hy, hveq, ?_, ?_, htail_nd, hsub⟩
        · exact Nat.find_min' hex_min_cyc ⟨by omega, _, _, hsub,
            fun z hz ↦ hwS z (List.mem_of_mem_drop (List.mem_of_mem_take hz))⟩
        · have hsub_tail : ((w.drop x).take (y - x + 1)).tail.toFinset ⊆ S := fun z hz ↦ hwS z
            (List.mem_of_mem_drop (List.mem_of_mem_take
              (List.mem_of_mem_tail (List.mem_toFinset.mp hz))))
          have hc_t := Finset.card_le_card hsub_tail
          rw [List.toFinset_card_of_nodup htail_nd, List.length_tail,
            isWalk_length hsub] at hc_t
          omega
      by_cases hcmin_eq_S : cmin = S.card
      · have hstep_eqS : ∀ q, (∃ w, IsWalk A (t₂ + (q + 1) * cmin) u v w ∧ ∀ z ∈ w, z ∈ S) →
            ∃ w, IsWalk A (t₂ + q * cmin) u v w ∧ ∀ z ∈ w, z ∈ S := by
          rintro q ⟨wq, hwq, hwqS⟩
          have hnd : ¬ wq.Nodup := by
            intro hnd; have hc := Finset.card_le_card (fun x hx ↦ hwqS x (List.mem_toFinset.mp hx))
            rw [List.toFinset_card_of_nodup hnd, isWalk_length hwq] at hc
            have : S.card < t₂ + (q + 1) * cmin + 1 := by
              rw [hcmin_eq_S]; zify [show 1 ≤ S.card by omega]; nlinarith
            omega
          obtain ⟨x, y, hxy, hy, hveq, hc_ge, hc_le, _, _⟩ := hex_simple_len hwq hwqS hnd
          have hc_eq : y - x = cmin := by omega
          have hex := isWalk_excise hwq x y (le_of_lt hxy) hy hveq
          rw [hc_eq, show t₂ + (q + 1) * cmin - cmin = t₂ + q * cmin by
            rw [Nat.add_mul, Nat.one_mul]; omega] at hex
          exact ⟨_, hex, isWalk_mem_excise x y hwqS⟩
        have hdown : ∀ r ≤ K, ∃ w, IsWalk A (t₂ + (K - r) * cmin) u v w ∧ ∀ z ∈ w, z ∈ S := by
          intro r; induction r with
          | zero => simpa using hpump_cmin
          | succ r ih =>
            intro hr; have h1 := ih (by omega)
            rw [show K - r = (K - (r + 1)) + 1 by omega] at h1
            exact hstep_eqS (K - (r + 1)) h1
        simpa using hdown K le_rfl
      · have hcmin_sub1 : cmin = S.card - 1 := by omega
        have hm3 : 3 ≤ S.card := by
          by_cases hSc2' : S.card = 2
          · rw [hSc2'] at hcmin_sub1 ht₂ hd_um hper_ok; simp at hcmin_sub1 ht₂ hd_um hper_ok; omega
          · omega
        have hdown : ∀ r ≤ K - S.card,
            ∃ w, IsWalk A (t₂ + (K - r) * cmin) u v w ∧ ∀ z ∈ w, z ∈ S := by
          intro r; induction r with
          | zero => simpa using hpump_cmin
          | succ r ih =>
            intro hr; have h1 := ih (by omega)
            rw [show K - r = (K - (r + 1)) + 1 by omega, Nat.add_mul, Nat.one_mul,
              ← Nat.add_assoc] at h1
            have hge : (S.card - 1) ^ 2 + 1 + S.card * cmin ≤
                t₂ + (K - (r + 1)) * cmin + cmin := by
              have h1' : S.card ≤ (K - (r + 1)) + 1 := by omega
              have h2' : S.card * cmin ≤ ((K - (r + 1)) + 1) * cmin :=
                Nat.mul_le_mul_right cmin h1'
              rw [Nat.add_mul, Nat.one_mul] at h2'; omega
            have h2 := scc_step_sub1 A S hu hwcm hwcmS hcmin_sub1
              hex_simple_len _ hge h1
            rwa [Nat.add_sub_cancel] at h2
        have hremS := hdown (K - S.card) le_rfl
        rw [show K - (K - S.card) = S.card by omega] at hremS
        exact scc_down_small A S hu hv hcmin1 hwcm hwcmS hwcm_tail_nd hm3 hcmin_sub1
          (fun hc1 hwc hwcS ↦ Nat.find_min' hex_min_cyc ⟨hc1, _, _, hwc, hwcS⟩)
          hex_simple_len t₂ ht₂ S.card le_rfl hremS

private lemma nat_sub_sq_add_sub_le {n s : ℕ} (hs1 : 1 ≤ s) (hsn : s + 2 ≤ n) :
    (n - s - 1) ^ 2 + (n - s) ≤ (n - 1) ^ 2 + 1 - s := by
  have hs_le : s ≤ (n - 1) ^ 2 + 1 := by
    have : s ≤ n - 1 := by omega
    have : n - 1 ≤ (n - 1) ^ 2 := Nat.le_self_pow (by omega) _
    omega
  have hmul : (2 * (s : ℤ) - 1) * (s + 1) ≤ (2 * (s : ℤ) - 1) * (n - 1) := by
    have h1 : (0 : ℤ) ≤ 2 * (s : ℤ) - 1 := by omega
    have h2 : (s : ℤ) + 1 ≤ (n : ℤ) - 1 := by omega
    exact mul_le_mul_of_nonneg_left h2 h1
  zify [hs1, show s ≤ n - 1 by omega, show 1 ≤ n - s by omega, show s ≤ n by omega,
    show 1 ≤ n by omega, hs_le]
  nlinarith [hmul]

private lemma nat_sub_one_sub_sq_add_one_le {n s : ℕ}
    (hs1 : 1 ≤ s) (hsn : s ≤ n - 1) (hn : 2 ≤ n) :
    (n - 1 - s) ^ 2 + 1 ≤ (n - 1) ^ 2 + 1 - s := by
  have hs_sq : s ≤ (n - 1) ^ 2 + 1 := by
    have : n - 1 ≤ (n - 1) ^ 2 := Nat.le_self_pow (by omega) _
    omega
  have h1 : (s : ℤ) * (2 * ((n : ℤ) - 1) - (s : ℤ) - 1) ≥ 0 := by
    have ha : (0 : ℤ) ≤ s := by omega
    have hb : (0 : ℤ) ≤ 2 * ((n : ℤ) - 1) - (s : ℤ) - 1 := by omega
    exact mul_nonneg ha hb
  zify [hs1, hsn, show 1 ≤ n by omega, hs_sq]
  linarith

private lemma exists_walk_contract_lcmIcc {n : ℕ}
    (A : Matrix (Fin n) (Fin n) AddIdempSemiring.D2) (hn : 2 ≤ n) {i j : Fin n}
    {w : List (Fin n)} (hw : IsWalk A ((n - 1) ^ 2 + 1 + lcmIcc n) i j w) :
    ∃ w' : List (Fin n), IsWalk A ((n - 1) ^ 2 + 1) i j w' := by
  classical
  let L := (n - 1) ^ 2 + 1 + lcmIcc n
  have hlen : w.length = L + 1 := isWalk_length hw
  let C_set : Finset (Finset (Fin n)) :=
    (Finset.univ : Finset (Fin (L + 1))).image fun t ↦ sccOf A (w[t.1]'(by omega))
  have hC_disj : (C_set : Set (Finset (Fin n))).PairwiseDisjoint id := by
    intro S₁ h₁ S₂ h₂ hne; rw [Function.onFun_apply, id_eq, id_eq, Finset.disjoint_left]
    intro z hz₁ hz₂
    rcases Finset.mem_image.mp h₁ with ⟨t₁, _, rfl⟩
    rcases Finset.mem_image.mp h₂ with ⟨t₂, _, rfl⟩
    exact hne ((sccOf_eq_of_mem A hz₁).symm.trans (sccOf_eq_of_mem A hz₂))
  have hC_card_sum : ∑ S ∈ C_set, S.card ≤ n := by
    have hcard_u := Finset.card_biUnion (s := C_set) (t := id) hC_disj
    simp only [id_eq] at hcard_u
    rw [← hcard_u]
    exact le_trans (Finset.card_le_univ _) (by simp)
  have hex_t : ∀ S ∈ C_set, ∃ t, ∃ (_ : t ≤ L), sccOf A (w[t]'(by omega)) = S := by
    intro S hS; rcases Finset.mem_image.mp hS with ⟨t, _, rfl⟩
    exact ⟨t.1, by omega, rfl⟩
  let firstIdx : Finset (Fin n) → ℕ := fun S ↦
    if hS : S ∈ C_set then Nat.find (hex_t S hS) else 0
  have hex_d : ∀ S ∈ C_set, ∃ d, ∃ (_ : d ≤ L), sccOf A (w[L - d]'(by omega)) = S := by
    intro S hS; obtain ⟨t, ht, hSt⟩ := hex_t S hS
    refine ⟨L - t, by omega, ?_⟩; convert hSt using 3; omega
  let lastIdx : Finset (Fin n) → ℕ := fun S ↦
    if hS : S ∈ C_set then L - Nat.find (hex_d S hS) else 0
  have hfirst_le : ∀ {S}, (hS : S ∈ C_set) → firstIdx S ≤ L := by
    intro S hS; simp only [firstIdx, hS, ↓reduceDIte]
    exact (Nat.find_spec (hex_t S hS)).1
  have hlast_le : ∀ {S}, (hS : S ∈ C_set) → lastIdx S ≤ L := by
    intro S hS; simp only [lastIdx, hS, ↓reduceDIte]; omega
  have hfirst_spec : ∀ {S}, (hS : S ∈ C_set) →
      firstIdx S ≤ L ∧ sccOf A (w[firstIdx S]'(by have := hfirst_le hS; omega)) = S := by
    intro S hS; refine ⟨hfirst_le hS, ?_⟩
    have hspec := (Nat.find_spec (hex_t S hS)).2
    have hfeq : firstIdx S = Nat.find (hex_t S hS) := by simp [firstIdx, hS]
    simp only [hfeq]; exact hspec
  have hlast_spec : ∀ {S}, (hS : S ∈ C_set) →
      lastIdx S ≤ L ∧ sccOf A (w[lastIdx S]'(by have := hlast_le hS; omega)) = S := by
    intro S hS; refine ⟨hlast_le hS, ?_⟩
    have hspec := (Nat.find_spec (hex_d S hS)).2
    have hleq : lastIdx S = L - Nat.find (hex_d S hS) := by simp [lastIdx, hS]
    simp only [hleq]; exact hspec
  have hmem_Icc_iff : ∀ {S} (hS : S ∈ C_set) {t} (ht : t ≤ L),
      t ∈ Finset.Icc (firstIdx S) (lastIdx S) ↔ sccOf A (w[t]'(by omega)) = S := by
    intro S hS t ht; rw [Finset.mem_Icc]
    refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun heq ↦ ?_⟩
    · have hf := hfirst_spec hS; have hl := hlast_spec hS
      have hsame : InSameSCC A (w[firstIdx S]'(by have := hf.1; omega))
          (w[lastIdx S]'(by have := hl.1; omega)) := by
        have hs_l : w[lastIdx S]'(by have := hl.1; omega) ∈ S := mem_of_sccOf_eq hl.2
        have hmem_l : w[lastIdx S]'(by have := hl.1; omega) ∈
            sccOf A (w[firstIdx S]'(by have := hf.1; omega)) :=
          hf.2.symm ▸ hs_l
        exact (mem_sccOf_iff A _ _).mp hmem_l
      obtain ⟨L_ba, w_ba, hw_ba⟩ := (canReach_iff A _ _).mp (((inSameSCC_iff A _ _).mp hsame).2)
      have hreach_ft : CanReach A (w[firstIdx S]'(by have := hf.1; omega)) (w[t]'(by omega)) :=
        (canReach_iff A _ _).mpr ⟨t - firstIdx S, _, isWalk_subwalk hw (firstIdx S) t h1
          (le_trans h2 hl.1)⟩
      have hreach_tf : CanReach A (w[t]'(by omega)) (w[firstIdx S]'(by have := hf.1; omega)) :=
        (canReach_iff A _ _).mpr ⟨(lastIdx S - t) + L_ba, _,
          isWalk_append (isWalk_subwalk hw t (lastIdx S) h2 hl.1) hw_ba⟩
      have hmem_t : w[t]'(by omega) ∈ sccOf A (w[firstIdx S]'(by have := hf.1; omega)) :=
        (mem_sccOf_iff A _ _).mpr ((inSameSCC_iff A _ _).mpr ⟨hreach_ft, hreach_tf⟩)
      exact (sccOf_eq_of_mem A hmem_t).trans hf.2
    · refine ⟨?_, ?_⟩
      · have hfeq : firstIdx S = Nat.find (hex_t S hS) := by simp [firstIdx, hS]
        rw [hfeq]; exact Nat.find_min' (hex_t S hS) ⟨ht, heq⟩
      · have hd_min := Nat.find_min' (hex_d S hS) (m := L - t) ⟨by omega, by
          convert heq using 3; omega⟩
        have hleq : lastIdx S = L - Nat.find (hex_d S hS) := by simp [lastIdx, hS]
        rw [hleq]; omega
  have hpart : Finset.range (L + 1) =
      C_set.biUnion fun S ↦ Finset.Icc (firstIdx S) (lastIdx S) := by
    ext t; simp only [Finset.mem_range, Finset.mem_biUnion]
    refine ⟨fun ht ↦ ?_, fun ⟨S, hS, ht⟩ ↦ ?_⟩
    · have hS : sccOf A (w[t]'(by omega)) ∈ C_set :=
        Finset.mem_image.mpr ⟨⟨t, ht⟩, Finset.mem_univ _, rfl⟩
      exact ⟨_, hS, (hmem_Icc_iff hS (by omega)).mpr rfl⟩
    · have hl := (hlast_spec hS).1; rw [Finset.mem_Icc] at ht; omega
  have hpart_disj : (C_set : Set (Finset (Fin n))).PairwiseDisjoint
      fun S ↦ Finset.Icc (firstIdx S) (lastIdx S) := by
    intro S₁ h₁ S₂ h₂ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro t ht₁ ht₂
    have hl₁ := (hlast_spec h₁).1; rw [Finset.mem_Icc] at ht₁
    have heq₁ := (hmem_Icc_iff h₁ (by omega)).mp (Finset.mem_Icc.mpr ht₁)
    have heq₂ := (hmem_Icc_iff h₂ (by omega)).mp ht₂
    exact hne (heq₁.symm.trans heq₂)
  have hlen_sum : L + 1 = ∑ S ∈ C_set, (lastIdx S - firstIdx S + 1) := by
    have hc := congrArg Finset.card hpart
    rw [Finset.card_range, Finset.card_biUnion hpart_disj] at hc
    refine hc.trans (Finset.sum_congr rfl fun S hS ↦ ?_)
    have hf := hfirst_spec hS
    have hfl : firstIdx S ≤ lastIdx S :=
      (Finset.mem_Icc.mp ((hmem_Icc_iff hS hf.1).mpr hf.2)).2
    rw [Nat.card_Icc]; omega
  have hS_pos : ∀ S ∈ C_set, 1 ≤ S.card := by
    intro S hS; have hf := hfirst_spec hS
    exact Finset.card_pos.mpr ⟨_, mem_of_sccOf_eq hf.2⟩
  have hfl_all : ∀ {S} (hS : S ∈ C_set), firstIdx S ≤ lastIdx S := fun hS ↦
    (Finset.mem_Icc.mp ((hmem_Icc_iff hS (hfirst_spec hS).1).mpr (hfirst_spec hS).2)).2
  have hseg_walk : ∀ {S} (hS : S ∈ C_set), IsWalk A (lastIdx S - firstIdx S)
      (w[firstIdx S]'(by have := hfirst_le hS; omega))
      (w[lastIdx S]'(by have := hlast_le hS; omega))
      ((w.drop (firstIdx S)).take (lastIdx S - firstIdx S + 1)) := fun hS ↦
    isWalk_subwalk hw (firstIdx _) (lastIdx _) (hfl_all hS) (hlast_le hS)
  have hseg_mem : ∀ {S} (hS : S ∈ C_set),
      ∀ z ∈ (w.drop (firstIdx S)).take (lastIdx S - firstIdx S + 1), z ∈ S := by
    intro S hS z hz; obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hz
    have hidx_lt : idx < lastIdx S - firstIdx S + 1 := by
      have := isWalk_length (hseg_walk hS); omega
    have hfirst_idx_lt : firstIdx S + idx < w.length := by
      have := hlast_le hS; have := hfl_all hS; omega
    have hget : ((w.drop (firstIdx S)).take (lastIdx S - firstIdx S + 1))[idx]'hidx =
        w[firstIdx S + idx]'hfirst_idx_lt := by
      rw [List.getElem_take, List.getElem_drop]
    rw [hget]
    have hmem_icc : firstIdx S + idx ∈ Finset.Icc (firstIdx S) (lastIdx S) := by
      have := hfl_all hS; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have h_eqS := (hmem_Icc_iff hS (by have := hlast_le hS; have := hfl_all hS; omega)).mp hmem_icc
    exact mem_of_sccOf_eq h_eqS
  have hscc_reach : ∀ {S} (hS : S ∈ C_set), ∀ x ∈ S, ∀ y ∈ S,
      ∃ L_xy w_xy, IsWalk A L_xy x y w_xy ∧ ∀ z ∈ w_xy, z ∈ S := by
    intro S hS x hx y hy
    have hf := hfirst_spec hS
    have hx_u : x ∈ sccOf A (w[firstIdx S]'(by have := hf.1; omega)) := hf.2.symm ▸ hx
    have hy_u : y ∈ sccOf A (w[firstIdx S]'(by have := hf.1; omega)) := hf.2.symm ▸ hy
    have hxy_scc : y ∈ sccOf A x := (sccOf_eq_of_mem A hx_u).symm ▸ hy_u
    have hxy_in := (inSameSCC_iff A x y).mp ((mem_sccOf_iff A x y).mp hxy_scc)
    obtain ⟨L_xy, w_xy, hw_xy⟩ := (canReach_iff A _ _).mp hxy_in.1
    refine ⟨L_xy, w_xy, hw_xy, fun z hz ↦ ?_⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hz
    have hk_le : k ≤ L_xy := by have := isWalk_length hw_xy; omega
    obtain ⟨L_yx, w_yx, hw_yx⟩ := (canReach_iff A _ _).mp hxy_in.2
    have hreach_xk : CanReach A x (w_xy[k]'hk) :=
      (canReach_iff A _ _).mpr ⟨k, _, isWalk_take hw_xy k hk_le⟩
    have hreach_kx : CanReach A (w_xy[k]'hk) x :=
      (canReach_iff A _ _).mpr ⟨(L_xy - k) + L_yx, _,
        isWalk_append (isWalk_drop hw_xy k hk_le) hw_yx⟩
    have hz_x : w_xy[k]'hk ∈ sccOf A x :=
      (mem_sccOf_iff A _ _).mpr ((inSameSCC_iff A _ _).mpr ⟨hreach_xk, hreach_kx⟩)
    exact hf.2 ▸ (sccOf_eq_of_mem A hx_u ▸ hz_x)
  have hreassemble : ∀ (len : Finset (Fin n) → ℕ)
      (hseg : ∀ {S} (hS : S ∈ C_set), ∃ seg, IsWalk A (len S)
        (w[firstIdx S]'(by have := hfirst_le hS; omega))
        (w[lastIdx S]'(by have := hlast_le hS; omega)) seg),
      ∀ (rem : ℕ) (pos : ℕ) (hpos : pos ≤ L) (S₀ : Finset (Fin n)) (hS₀ : S₀ ∈ C_set),
        L + 1 - pos ≤ rem → firstIdx S₀ = pos →
        ∃ (w_tot : List (Fin n)),
          IsWalk A ((∑ S ∈ C_set.filter (fun S ↦ pos ≤ firstIdx S), len S) +
            ((C_set.filter (fun S ↦ pos ≤ firstIdx S)).card - 1))
            (w[pos]'(by omega)) j w_tot := by
    intro len hseg rem
    induction rem with
    | zero => intro pos hpos _ _ hrem _; omega
    | succ rem ih =>
      intro pos hpos S₀ hS₀ hrem hfirst₀
      let Fpos := C_set.filter (fun S ↦ pos ≤ firstIdx S)
      have hS₀_in : S₀ ∈ Fpos := Finset.mem_filter.mpr ⟨hS₀, by omega⟩
      by_cases hlast_eq : lastIdx S₀ = L
      · have hF_eq : Fpos = {S₀} := by
          ext S; simp only [Fpos, Finset.mem_filter, Finset.mem_singleton]
          refine ⟨fun ⟨hS, hle⟩ ↦ ?_, fun h ↦ h ▸ ⟨hS₀, by omega⟩⟩
          by_contra hne
          have hdisj := hpart_disj hS₀ hS (Ne.symm hne)
          change Disjoint (Finset.Icc (firstIdx S₀) (lastIdx S₀))
            (Finset.Icc (firstIdx S) (lastIdx S)) at hdisj
          have hfl_S := hfl_all hS
          have hf_S_le : firstIdx S ≤ L := hfirst_le hS
          have hmem₀ : firstIdx S ∈ Finset.Icc (firstIdx S₀) (lastIdx S₀) :=
            Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          have hmem₁ : firstIdx S ∈ Finset.Icc (firstIdx S) (lastIdx S) :=
            Finset.mem_Icc.mpr ⟨le_rfl, hfl_S⟩
          exact (Finset.disjoint_left.mp hdisj hmem₀) hmem₁
        obtain ⟨seg, hseg₀⟩ := hseg hS₀
        have hj_eq : w[lastIdx S₀]'(by have := hlast_le hS₀; omega) = j := by
          simpa [hlast_eq] using isWalk_getElem_last hw (by omega)
        have hpos_eq : w[firstIdx S₀]'(by have := hfirst_le hS₀; omega) = w[pos]'(by omega) := by
          congr 1
        have hF_eq' : C_set.filter (fun S ↦ pos ≤ firstIdx S) = {S₀} := hF_eq
        rw [hF_eq', Finset.sum_singleton, Finset.card_singleton, Nat.sub_self, Nat.add_zero]
        rw [hpos_eq, hj_eq] at hseg₀
        exact ⟨seg, hseg₀⟩
      · have hlast_lt : lastIdx S₀ < L := lt_of_le_of_ne (hlast_le hS₀) hlast_eq
        let pos' := lastIdx S₀ + 1
        have hpos'_le : pos' ≤ L := by omega
        let S₁ := sccOf A (w[pos']'(by omega))
        have hS₁ : S₁ ∈ C_set :=
          Finset.mem_image.mpr ⟨⟨pos', by omega⟩, Finset.mem_univ _, rfl⟩
        have hS₁_ne : S₁ ≠ S₀ := by
          intro heq
          have hmem : pos' ∈ Finset.Icc (firstIdx S₀) (lastIdx S₀) :=
            (hmem_Icc_iff hS₀ hpos'_le).mpr heq
          rw [Finset.mem_Icc] at hmem; omega
        have hfirst₁ : firstIdx S₁ = pos' := by
          have hle1 : firstIdx S₁ ≤ pos' :=
            (Finset.mem_Icc.mp ((hmem_Icc_iff hS₁ hpos'_le).mpr rfl)).1
          have hge1 : pos' ≤ firstIdx S₁ := by
            by_contra hlt; push Not at hlt
            have hf₁_in_S₀ : firstIdx S₁ ∈ Finset.Icc (firstIdx S₀) (lastIdx S₀) := by
              rw [Finset.mem_Icc]; refine ⟨?_, by omega⟩
              by_contra hlt2; push Not at hlt2
              have hf₀_in_S₁ : firstIdx S₀ ∈ Finset.Icc (firstIdx S₁) (lastIdx S₁) := by
                have hfl0 : firstIdx S₀ ≤ lastIdx S₀ := hfl_all hS₀
                have hlast₁ : pos' ≤ lastIdx S₁ :=
                  (Finset.mem_Icc.mp ((hmem_Icc_iff hS₁ hpos'_le).mpr rfl)).2
                rw [Finset.mem_Icc]; exact ⟨Nat.le_of_lt hlt2, le_trans (by omega) hlast₁⟩
              have heq_f := ((hmem_Icc_iff hS₁ (hfirst_le hS₀)).mp hf₀_in_S₁)
              exact hS₁_ne ((hfirst_spec hS₀).2.symm.trans heq_f).symm
            have heq_f := ((hmem_Icc_iff hS₀ (hfirst_le hS₁)).mp hf₁_in_S₀)
            exact hS₁_ne ((hfirst_spec hS₁).2.symm.trans heq_f)
          omega
        let Fpos' := C_set.filter (fun S ↦ pos' ≤ firstIdx S)
        have hF_split : Fpos = insert S₀ Fpos' ∧ S₀ ∉ Fpos' := by
          refine ⟨?_, ?_⟩
          · ext S; simp only [Fpos, Fpos', Finset.mem_insert, Finset.mem_filter]
            refine ⟨fun ⟨hS, hle⟩ ↦ ?_, fun h ↦ ?_⟩
            · by_cases hEq : S = S₀
              · exact Or.inl hEq
              · refine Or.inr ⟨hS, ?_⟩
                by_contra hlt; push Not at hlt
                have hmem : firstIdx S ∈ Finset.Icc (firstIdx S₀) (lastIdx S₀) :=
                  Finset.mem_Icc.mpr ⟨by omega, by omega⟩
                have heq_s := (hmem_Icc_iff hS₀ (hfirst_le hS)).mp hmem
                exact hEq ((hfirst_spec hS).2.symm.trans heq_s)
            · rcases h with rfl | ⟨hS, hle⟩
              · exact ⟨hS₀, le_of_eq hfirst₀.symm⟩
              · have hfl0 : firstIdx S₀ ≤ lastIdx S₀ := hfl_all hS₀
                exact ⟨hS, le_trans (by omega) hle⟩
          · simp only [Fpos', Finset.mem_filter, not_and]
            intro _; have hfl0 := hfl_all hS₀; omega
        have hFpos'_ne : Fpos'.Nonempty := ⟨S₁, Finset.mem_filter.mpr ⟨hS₁, by omega⟩⟩
        have hrem' : L + 1 - pos' ≤ rem := by
          have hfl0 := hfl_all hS₀
          have : pos < pos' := by omega
          omega
        obtain ⟨wtail, hwtail⟩ := ih pos' hpos'_le S₁ hS₁ hrem' hfirst₁
        obtain ⟨seg, hseg₀⟩ := hseg hS₀
        have hedge : A (w[lastIdx S₀]'(by have := hlast_le hS₀; omega))
            (w[pos']'(by omega)) = AddIdempSemiring.D2.one := by
          simpa [pos'] using isWalk_step hw (lastIdx S₀) hlast_lt
        have hstep1 := isWalk_append hseg₀ (isWalk_single hedge)
        have hfull := isWalk_append hstep1 hwtail
        have hcard_eq : Fpos.card - 1 = 1 + (Fpos'.card - 1) := by
          rw [hF_split.1, Finset.card_insert_of_notMem hF_split.2]
          have hc1 : 1 ≤ Fpos'.card := Finset.card_pos.mpr hFpos'_ne
          omega
        have hsum_eq : ∑ S ∈ Fpos, len S = len S₀ + ∑ S ∈ Fpos', len S := by
          rw [hF_split.1, Finset.sum_insert hF_split.2]
        have hlen_tot : len S₀ + 1 + ((∑ S ∈ Fpos', len S) + (Fpos'.card - 1)) =
            (∑ S ∈ Fpos, len S) + (Fpos.card - 1) := by
          rw [hcard_eq, hsum_eq]; omega
        have hpos_eq : w[firstIdx S₀]'(by have := hfirst_le hS₀; omega) = w[pos]'(by omega) := by
          congr 1
        rw [hlen_tot, hpos_eq] at hfull
        exact ⟨_, hfull⟩
  have hC_ne : C_set.Nonempty := ⟨sccOf A (w[0]'(by omega)),
    Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩⟩
  let S_init := sccOf A (w[0]'(by omega))
  have hS_init : S_init ∈ C_set :=
    Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
  have hfirst_init : firstIdx S_init = 0 :=
    Nat.eq_zero_of_le_zero ((Finset.mem_Icc.mp ((hmem_Icc_iff hS_init (Nat.zero_le L)).mpr rfl)).1)
  have hassemble : ∀ (len : Finset (Fin n) → ℕ),
      (∀ {S} (hS : S ∈ C_set), ∃ seg, IsWalk A (len S)
        (w[firstIdx S]'(by have := hfirst_le hS; omega))
        (w[lastIdx S]'(by have := hlast_le hS; omega)) seg) →
      ∑ S ∈ C_set, len S + (C_set.card - 1) = (n - 1) ^ 2 + 1 →
      ∃ w' : List (Fin n), IsWalk A ((n - 1) ^ 2 + 1) i j w' := by
    intro len hseg hlen_ok
    obtain ⟨w', hw'⟩ := hreassemble len hseg (L + 1) 0 (Nat.zero_le L) S_init hS_init
      (by omega) hfirst_init
    have hF0 : C_set.filter (fun S ↦ 0 ≤ firstIdx S) = C_set := by ext S; simp
    rw [hF0, hlen_ok] at hw'
    have hi0 : w[0]'(by omega) = i := isWalk_getElem_zero hw (by omega)
    rw [hi0] at hw'
    exact ⟨w', hw'⟩
  let C₁ := C_set.filter (fun S ↦ S.card = 1)
  let C₂ := C_set.filter (fun S ↦ 2 ≤ S.card)
  have hdisj : Disjoint C₂ C₁ := Finset.disjoint_left.mpr fun S h2 h1 ↦ by
    simp only [C₂, C₁, Finset.mem_filter] at h2 h1; omega
  have hunion : C_set = C₂ ∪ C₁ := by
    ext S; simp only [C₂, C₁, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun hS ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    have hp := hS_pos S hS
    by_cases h1 : S.card = 1 <;> [exact Or.inr ⟨hS, h1⟩; exact Or.inl ⟨hS, by omega⟩]
  have hC_split_card : C_set.card = C₂.card + C₁.card := by
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hC_sum_split : ∑ S ∈ C₂, S.card + C₁.card ≤ n := by
    have hsum1 : ∑ S ∈ C₁, S.card = C₁.card := by
      have : ∑ _ ∈ C₁, 1 = C₁.card := by simp
      rw [← this]; exact Finset.sum_congr rfl fun S hS ↦ (Finset.mem_filter.mp hS).2
    rw [hunion, Finset.sum_union hdisj, hsum1] at hC_card_sum
    exact hC_card_sum
  have hC₁_zero_walk : ∀ {S} (hS : S ∈ C₁), ∃ seg, IsWalk A 0
      (w[firstIdx S]'(by have := hfirst_le (Finset.mem_filter.mp hS).1; omega))
      (w[lastIdx S]'(by have := hlast_le (Finset.mem_filter.mp hS).1; omega)) seg := by
    intro S hS
    have hS' := (Finset.mem_filter.mp hS).1
    have hc1 := (Finset.mem_filter.mp hS).2
    have hf := hfirst_spec hS'; have hl := hlast_spec hS'
    have huS : w[firstIdx S]'(by have := hf.1; omega) ∈ S := mem_of_sccOf_eq hf.2
    have hvS : w[lastIdx S]'(by have := hl.1; omega) ∈ S := mem_of_sccOf_eq hl.2
    have heq := Finset.card_le_one.mp (by omega : S.card ≤ 1) _ hvS _ huS
    exact ⟨_, by rw [← heq]; exact isWalk_refl A _⟩
  have hsum_t : ∑ S ∈ C_set, (lastIdx S - firstIdx S) + C_set.card = L + 1 := by
    rw [hlen_sum, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  let T' := (n - 1) ^ 2 + 1 - (C_set.card - 1)
  have hC_card_le_n : C_set.card ≤ n := by
    have : C_set.card = ∑ _ ∈ C_set, 1 := by simp
    rw [this]; exact le_trans (Finset.sum_le_sum fun S hS ↦ hS_pos S hS) hC_card_sum
  have hT'_add : T' + (C_set.card - 1) = (n - 1) ^ 2 + 1 := by
    have hC1 : 1 ≤ C_set.card := Finset.card_pos.mpr hC_ne
    have : C_set.card - 1 ≤ (n - 1) ^ 2 + 1 := by
      have : C_set.card - 1 ≤ n - 1 := by omega
      have : n - 1 ≤ (n - 1) ^ 2 := Nat.le_self_pow (by omega) _
      omega
    dsimp only [T']; omega
  have hC₂_per : ∀ (S : Finset (Fin n)) (hS2 : S ∈ C₂), ∃ g : ℕ, 1 ≤ g ∧ g ≤ S.card ∧
      ∀ (t' : ℕ), (S.card - 1) ^ 2 + 1 ≤ t' →
        t' % g = (lastIdx S - firstIdx S) % g →
        ∃ seg, IsWalk A t'
          (w[firstIdx S]'(by have := hfirst_le (Finset.mem_filter.mp hS2).1; omega))
          (w[lastIdx S]'(by have := hlast_le (Finset.mem_filter.mp hS2).1; omega)) seg := by
    intro S hS2
    have hS := (Finset.mem_filter.mp hS2).1
    have hSc2 := (Finset.mem_filter.mp hS2).2
    have hf := hfirst_spec hS; have hl := hlast_spec hS
    let uS := w[firstIdx S]'(by have := hf.1; omega)
    let vS := w[lastIdx S]'(by have := hl.1; omega)
    have huS : uS ∈ S := mem_of_sccOf_eq hf.2
    have hvS : vS ∈ S := mem_of_sccOf_eq hl.2
    have hcyc_S : ∃ c ≥ 1, ∃ wc, IsWalk A c uS uS wc ∧ ∀ z ∈ wc, z ∈ S := by
      obtain ⟨y, hyS, hyu⟩ := Finset.exists_mem_ne (by omega : 1 < S.card) uS
      obtain ⟨L_uy, w_uy, hw_uy, hw_uyS⟩ := hscc_reach hS uS huS y hyS
      obtain ⟨L_yu, w_yu, hw_yu, hw_yuS⟩ := hscc_reach hS y hyS uS huS
      have hLuy1 : 1 ≤ L_uy := by
        by_contra h0; push Not at h0
        have hL0 : L_uy = 0 := by omega
        have h0eq := isWalk_getElem_zero hw_uy (by have := isWalk_length hw_uy; omega)
        have hLeq := isWalk_getElem_last hw_uy (by have := isWalk_length hw_uy; omega)
        simp only [hL0] at hLeq; exact hyu (hLeq.symm.trans h0eq)
      exact ⟨L_uy + L_yu, by omega, _, isWalk_append hw_uy hw_yu, isWalk_mem_append hw_uyS hw_yuS⟩
    obtain ⟨g, hg1, hgS, hper⟩ := scc_period_periodic A S huS (hscc_reach hS) hcyc_S
    refine ⟨g, hg1, hgS, fun t' ht' hmod ↦ ?_⟩
    obtain ⟨seg, hseg, _⟩ := hper uS vS huS hvS (lastIdx S - firstIdx S) t' ht' hmod.symm
      ⟨_, hseg_walk hS, hseg_mem hS⟩
    exact ⟨seg, hseg⟩
  have hC₂_per_ex : ∀ S : Finset (Fin n), ∃ g : ℕ, (hS2 : S ∈ C₂) →
      1 ≤ g ∧ g ≤ S.card ∧ ∀ (t' : ℕ), (S.card - 1) ^ 2 + 1 ≤ t' →
        t' % g = (lastIdx S - firstIdx S) % g →
        ∃ seg, IsWalk A t'
          (w[firstIdx S]'(by have := hfirst_le (Finset.mem_filter.mp hS2).1; omega))
          (w[lastIdx S]'(by have := hlast_le (Finset.mem_filter.mp hS2).1; omega)) seg := by
    intro S
    by_cases hS2 : S ∈ C₂
    · obtain ⟨g, h1, h2, h3⟩ := hC₂_per S hS2
      exact ⟨g, fun _ ↦ ⟨h1, h2, h3⟩⟩
    · exact ⟨1, fun h ↦ (hS2 h).elim⟩
  choose gFun hgFun using hC₂_per_ex
  let baseFun : Finset (Fin n) → ℕ := fun S ↦
    let m := (S.card - 1) ^ 2 + 1
    let g := gFun S
    let t := lastIdx S - firstIdx S
    m + (t % g + g - m % g) % g
  have hbase_ge : ∀ S ∈ C₂, (S.card - 1) ^ 2 + 1 ≤ baseFun S := fun _ _ ↦ Nat.le_add_right _ _
  have hbase_le : ∀ S ∈ C₂, baseFun S ≤ (S.card - 1) ^ 2 + S.card := by
    intro S hS; dsimp only [baseFun]
    have hg1 := (hgFun S hS).1
    have hlt := Nat.mod_lt ((lastIdx S - firstIdx S) % gFun S + gFun S -
      ((S.card - 1) ^ 2 + 1) % gFun S) hg1
    have := (hgFun S hS).2.1; omega
  have hbase_mod : ∀ S ∈ C₂, baseFun S % gFun S = (lastIdx S - firstIdx S) % gFun S := by
    intro S hS; dsimp only [baseFun]
    have hg1 := (hgFun S hS).1
    have h1 : ((S.card - 1) ^ 2 + 1) % gFun S < gFun S := Nat.mod_lt _ hg1
    have h2 : (lastIdx S - firstIdx S) % gFun S < gFun S := Nat.mod_lt _ hg1
    have hadd : ((S.card - 1) ^ 2 + 1) % gFun S +
        ((lastIdx S - firstIdx S) % gFun S + gFun S - ((S.card - 1) ^ 2 + 1) % gFun S) % gFun S ≡
        ((S.card - 1) ^ 2 + 1) % gFun S +
          ((lastIdx S - firstIdx S) % gFun S + gFun S - ((S.card - 1) ^ 2 + 1) % gFun S)
          [MOD gFun S] :=
      Nat.ModEq.add_left _ (Nat.mod_modEq _ (gFun S))
    have hsub : ((S.card - 1) ^ 2 + 1) % gFun S +
        ((lastIdx S - firstIdx S) % gFun S + gFun S - ((S.card - 1) ^ 2 + 1) % gFun S) =
        (lastIdx S - firstIdx S) % gFun S + gFun S := by omega
    rw [Nat.add_mod]
    have hmod_eq : (((S.card - 1) ^ 2 + 1) % gFun S +
        ((lastIdx S - firstIdx S) % gFun S + gFun S -
          ((S.card - 1) ^ 2 + 1) % gFun S) % gFun S) % gFun S =
        ((lastIdx S - firstIdx S) % gFun S + gFun S) % gFun S := by
      calc (((S.card - 1) ^ 2 + 1) % gFun S +
            ((lastIdx S - firstIdx S) % gFun S + gFun S -
              ((S.card - 1) ^ 2 + 1) % gFun S) % gFun S) % gFun S
          = (((S.card - 1) ^ 2 + 1) % gFun S +
            ((lastIdx S - firstIdx S) % gFun S + gFun S -
              ((S.card - 1) ^ 2 + 1) % gFun S)) % gFun S := hadd
        _ = ((lastIdx S - firstIdx S) % gFun S + gFun S) % gFun S := by rw [hsub]
    rw [Nat.add_mod] at hmod_eq
    simpa [Nat.mod_mod] using hmod_eq
  by_cases hC₁_act : ∃ S₁ ∈ C₁, 1 ≤ lastIdx S₁ - firstIdx S₁
  · obtain ⟨S₁, hS₁, ht₁⟩ := hC₁_act
    have hS₁' := (Finset.mem_filter.mp hS₁).1
    have hc₁ := (Finset.mem_filter.mp hS₁).2
    have hS₁_any : ∀ len : ℕ, ∃ seg, IsWalk A len
        (w[firstIdx S₁]'(by have := hfirst_le hS₁'; omega))
        (w[lastIdx S₁]'(by have := hlast_le hS₁'; omega)) seg := by
      intro len
      have hf := hfirst_spec hS₁'; have hl := hlast_spec hS₁'
      have huS : w[firstIdx S₁]'(by have := hf.1; omega) ∈ S₁ := mem_of_sccOf_eq hf.2
      have hvS : w[lastIdx S₁]'(by have := hl.1; omega) ∈ S₁ := mem_of_sccOf_eq hl.2
      have huv : w[lastIdx S₁]'(by have := hl.1; omega) =
          w[firstIdx S₁]'(by have := hf.1; omega) :=
        Finset.card_le_one.mp (by omega : S₁.card ≤ 1) _ hvS _ huS
      have hm1 : w[firstIdx S₁ + 1]'(by have := hlast_le hS₁'; omega) ∈ S₁ := by
        have hmem_icc : firstIdx S₁ + 1 ∈ Finset.Icc (firstIdx S₁) (lastIdx S₁) :=
          Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have heq := (hmem_Icc_iff hS₁' (by have := hlast_le hS₁'; omega)).mp hmem_icc
        exact mem_of_sccOf_eq heq
      have heq1 : w[firstIdx S₁ + 1]'(by have := hlast_le hS₁'; omega) =
          w[firstIdx S₁]'(by have := hf.1; omega) :=
        Finset.card_le_one.mp (by omega : S₁.card ≤ 1) _ hm1 _ huS
      have hstep1 := isWalk_step hw (firstIdx S₁) (by have := hlast_le hS₁'; omega)
      rw [heq1] at hstep1
      obtain ⟨seg, hseg, _⟩ := isWalk_repeatClosed (isWalk_single hstep1) len
      rw [Nat.mul_one] at hseg
      rw [huv]
      exact ⟨seg, hseg⟩
    have hsum_base_le : ∑ S ∈ C₂, baseFun S ≤ T' := by
      have hle1 : ∑ S ∈ C₂, baseFun S ≤ ∑ S ∈ C₂, ((S.card - 1) ^ 2 + S.card) :=
        Finset.sum_le_sum hbase_le
      by_cases hC₂0 : C₂.card = 0
      · rw [Finset.card_eq_zero.mp hC₂0, Finset.sum_empty]; exact Nat.zero_le T'
      · by_cases hC₂1 : C₂.card = 1
        · obtain ⟨S, hS⟩ := Finset.card_eq_one.mp hC₂1
          have hS_in : S ∈ C₂ := hS ▸ Finset.mem_singleton_self S
          have hSc2 := (Finset.mem_filter.mp hS_in).2
          have h1s : 1 ≤ C₁.card := Finset.card_pos.mpr ⟨S₁, hS₁⟩
          have hsum_s : S.card + C₁.card ≤ n := by simpa [hS] using hC_sum_split
          have hcalc : (S.card - 1) ^ 2 + S.card ≤ (n - 1) ^ 2 + 1 - C₁.card := by
            have hle_ns : S.card ≤ n - C₁.card := by omega
            have hsq : (S.card - 1) ^ 2 ≤ (n - C₁.card - 1) ^ 2 :=
              Nat.pow_le_pow_left (by omega) 2
            have hstep_z : (n - C₁.card - 1) ^ 2 + (n - C₁.card) ≤ (n - 1) ^ 2 + 1 - C₁.card :=
              nat_sub_sq_add_sub_le h1s (by omega)
            exact le_trans (Nat.add_le_add hsq hle_ns) hstep_z
          have hT'eq : T' = (n - 1) ^ 2 + 1 - C₁.card := by
            dsimp only [T']; rw [hC_split_card, hC₂1]; simp
          rw [hS, Finset.sum_singleton, hT'eq]
          exact le_trans (hbase_le S hS_in) hcalc
        · have hm2 : 2 ≤ C₂.card := by omega
          obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hm2
          have hbound := multi_scc_slack_bound C₁ C₂ Finset.card
            (fun S hS ↦ (Finset.mem_filter.mp hS).2) n hC_sum_split hm2 a b ha hb hab
          have hT'eq : T' = (n - 1) ^ 2 + 1 - (C₂.card + C₁.card - 1) := by
            dsimp only [T']; rw [hC_split_card]
          rw [hT'eq]
          exact le_trans hle1 (le_trans (Nat.le_add_left _ _) hbound)
    let lenFun : Finset (Fin n) → ℕ := fun S ↦
      if S = S₁ then T' - ∑ S' ∈ C₂, baseFun S'
      else if S ∈ C₂ then baseFun S
      else 0
    have hS₁_not_C₂ : S₁ ∉ C₂ := Finset.disjoint_right.mp hdisj hS₁
    have hseg_ok : ∀ {S} (hS : S ∈ C_set), ∃ seg, IsWalk A (lenFun S)
        (w[firstIdx S]'(by have := hfirst_le hS; omega))
        (w[lastIdx S]'(by have := hlast_le hS; omega)) seg := by
      intro S hS
      by_cases h1 : S = S₁
      · subst h1; simp only [lenFun, ↓reduceIte]; exact hS₁_any _
      · by_cases h2 : S ∈ C₂
        · simp only [lenFun, h1, ↓reduceIte, h2]
          exact (hgFun S h2).2.2 (baseFun S) (hbase_ge S h2) (hbase_mod S h2)
        · have hC1_mem : S ∈ C₁ := by
            have hp := hS_pos S hS
            refine Finset.mem_filter.mpr ⟨hS, ?_⟩
            by_contra hne; exact h2 (Finset.mem_filter.mpr ⟨hS, by omega⟩)
          simp only [lenFun, h1, ↓reduceIte, h2]
          exact hC₁_zero_walk hC1_mem
    have hlen_ok : ∑ S ∈ C_set, lenFun S + (C_set.card - 1) = (n - 1) ^ 2 + 1 := by
      have hsum_C2 : ∑ S ∈ C₂, lenFun S = ∑ S ∈ C₂, baseFun S := by
        refine Finset.sum_congr rfl fun S hS ↦ ?_
        have hne : S ≠ S₁ := fun h ↦ hS₁_not_C₂ (h ▸ hS)
        simp [lenFun, hne, hS]
      have hsum_C1 : ∑ S ∈ C₁, lenFun S = T' - ∑ S' ∈ C₂, baseFun S' := by
        rw [← Finset.add_sum_erase C₁ lenFun hS₁]
        have h0 : ∑ S ∈ C₁.erase S₁, lenFun S = 0 := by
          refine Finset.sum_eq_zero fun S hS ↦ ?_
          have hne : S ≠ S₁ := (Finset.mem_erase.mp hS).1
          have hnot2 : S ∉ C₂ := Finset.disjoint_right.mp hdisj (Finset.mem_of_mem_erase hS)
          simp [lenFun, hne, hnot2]
        rw [h0, Nat.add_zero]; simp [lenFun]
      have hsum_all : ∑ S ∈ C_set, lenFun S = T' := by
        rw [hunion, Finset.sum_union hdisj, hsum_C2, hsum_C1, Nat.add_sub_of_le hsum_base_le]
      rw [hsum_all, hT'_add]
    exact hassemble lenFun hseg_ok hlen_ok
  · push Not at hC₁_act
    have hC₁_zero : ∀ S ∈ C₁, lastIdx S - firstIdx S = 0 := fun S hS ↦ by
      have := hC₁_act S hS; omega
    have hsum_C2_t : ∑ S ∈ C₂, (lastIdx S - firstIdx S) = T' + lcmIcc n := by
      have h1 : ∑ S ∈ C₁, (lastIdx S - firstIdx S) = 0 :=
        Finset.sum_eq_zero fun S hS ↦ hC₁_zero S hS
      have hsplit_t : ∑ S ∈ C_set, (lastIdx S - firstIdx S) =
          ∑ S ∈ C₂, (lastIdx S - firstIdx S) := by
        rw [hunion, Finset.sum_union hdisj, h1, Nat.add_zero]
      rw [hsplit_t] at hsum_t
      have hC1 : 1 ≤ C_set.card := Finset.card_pos.mpr hC_ne
      have hC_n1 : C_set.card - 1 ≤ (n - 1) ^ 2 + 1 := by
        have : C_set.card - 1 ≤ n - 1 := by omega
        have : n - 1 ≤ (n - 1) ^ 2 := Nat.le_self_pow (by omega) _
        omega
      dsimp only [L, T'] at hsum_t ⊢
      omega
    have hC₂_ne : C₂.Nonempty := by
      by_contra hC₂_empty
      rw [Finset.not_nonempty_iff_eq_empty] at hC₂_empty
      rw [hC₂_empty, Finset.sum_empty] at hsum_C2_t
      have hlcm := lcmIcc_pos n; omega
    by_cases hC₂_one : C₂.card = 1
    · obtain ⟨S₁, hS₁_eq⟩ := Finset.card_eq_one.mp hC₂_one
      have hS₁ : S₁ ∈ C₂ := hS₁_eq ▸ Finset.mem_singleton_self S₁
      have hS₁' := (Finset.mem_filter.mp hS₁).1
      have hSc2 := (Finset.mem_filter.mp hS₁).2
      have ht₁ : lastIdx S₁ - firstIdx S₁ = T' + lcmIcc n := by
        simpa [hS₁_eq] using hsum_C2_t
      have hT'_ge : (S₁.card - 1) ^ 2 + 1 ≤ T' := by
        have hsum_s : S₁.card + C₁.card ≤ n := by simpa [hS₁_eq] using hC_sum_split
        have hT'eq : T' = (n - 1) ^ 2 + 1 - C₁.card := by
          dsimp only [T']; rw [hC_split_card, hC₂_one]; omega
        rw [hT'eq]
        have hle_ns : S₁.card ≤ n - C₁.card := by omega
        have hsq : (S₁.card - 1) ^ 2 ≤ (n - 1 - C₁.card) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        have hCn : C₁.card ≤ n - 2 := by omega
        by_cases hs0 : C₁.card = 0
        · rw [hs0] at hsq ⊢; simp at hsq ⊢; omega
        · have hs1 : 1 ≤ C₁.card := by omega
          exact le_trans (Nat.add_le_add_right hsq 1)
            (nat_sub_one_sub_sq_add_one_le hs1 (by omega) hn)
      have hS₁_le_n : S₁.card ≤ n := by
        have hsum_s : S₁.card + C₁.card ≤ n := by simpa [hS₁_eq] using hC_sum_split
        omega
      have hg_dvd_lcm : gFun S₁ ∣ lcmIcc n :=
        dvd_lcmIcc (hgFun S₁ hS₁).1 (le_trans (hgFun S₁ hS₁).2.1 hS₁_le_n)
      have hmod1 : T' % gFun S₁ = (lastIdx S₁ - firstIdx S₁) % gFun S₁ := by
        rw [ht₁, Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp hg_dvd_lcm, Nat.add_zero, Nat.mod_mod]
      let lenFun : Finset (Fin n) → ℕ := fun S ↦ if S = S₁ then T' else 0
      have hseg_ok : ∀ {S} (hS : S ∈ C_set), ∃ seg, IsWalk A (lenFun S)
          (w[firstIdx S]'(by have := hfirst_le hS; omega))
          (w[lastIdx S]'(by have := hlast_le hS; omega)) seg := by
        intro S hS
        by_cases h1 : S = S₁
        · subst h1; simp only [lenFun, ↓reduceIte]
          exact (hgFun S hS₁).2.2 T' hT'_ge hmod1
        · have hC₁_mem : S ∈ C₁ := by
            have hnotin : S ∉ C₂ := by rw [hS₁_eq, Finset.mem_singleton]; exact h1
            have hp := hS_pos S hS
            refine Finset.mem_filter.mpr ⟨hS, ?_⟩
            by_contra hne; exact hnotin (Finset.mem_filter.mpr ⟨hS, by omega⟩)
          simp only [lenFun, h1, ↓reduceIte]; exact hC₁_zero_walk hC₁_mem
      have hlen_ok : ∑ S ∈ C_set, lenFun S + (C_set.card - 1) = (n - 1) ^ 2 + 1 := by
        rw [← Finset.add_sum_erase C_set lenFun hS₁']
        have h0 : ∑ S ∈ C_set.erase S₁, lenFun S = 0 :=
          Finset.sum_eq_zero fun S hS ↦ by simp [lenFun, (Finset.mem_erase.mp hS).1]
        rw [h0, Nat.add_zero]; simp only [lenFun, ↓reduceIte]; exact hT'_add
      exact hassemble lenFun hseg_ok hlen_ok
    · have hm2 : 2 ≤ C₂.card := by have := Finset.card_pos.mpr hC₂_ne; omega
      obtain ⟨S₀, hS₀, hS₀_min⟩ := Finset.exists_min_image C₂ gFun hC₂_ne
      obtain ⟨S_max, hS_max, hS_max_ge⟩ := Finset.exists_max_image C₂ Finset.card hC₂_ne
      have hex_pair : ∃ (Sa Sb : Finset (Fin n)), Sa ∈ C₂ ∧ Sb ∈ C₂ ∧ Sa ≠ Sb ∧
          (gFun S₀ - 1) * (S_max.card - 1) ≤ (Sa.card - 1) * (Sb.card - 1) := by
        by_cases heq : S₀ = S_max
        · obtain ⟨S₁, hS₁, hne⟩ := Finset.exists_mem_ne (by omega : 1 < C₂.card) S₀
          refine ⟨S₁, S₀, hS₁, hS₀, hne, ?_⟩
          have hg_le1 : gFun S₀ ≤ S₁.card := le_trans (hS₀_min S₁ hS₁) (hgFun S₁ hS₁).2.1
          rw [← heq]
          exact Nat.mul_le_mul_right _ (Nat.sub_le_sub_right hg_le1 1)
        · refine ⟨S₀, S_max, hS₀, hS_max, heq, ?_⟩
          exact Nat.mul_le_mul_right _ (Nat.sub_le_sub_right (hgFun S₀ hS₀).2.1 1)
      obtain ⟨Sa, Sb, ha2, hb2, hab2, hprod_le⟩ := hex_pair
      have hbound := multi_scc_slack_bound C₁ C₂ Finset.card
        (fun S hS ↦ (Finset.mem_filter.mp hS).2) n hC_sum_split hm2 Sa Sb ha2 hb2 hab2
      have hT'eq : T' = (n - 1) ^ 2 + 1 - (C₂.card + C₁.card - 1) := by
        dsimp only [T']; rw [hC_split_card]
      have hbase_le_sum : ∑ S ∈ C₂, baseFun S ≤ ∑ S ∈ C₂, ((S.card - 1) ^ 2 + S.card) :=
        Finset.sum_le_sum hbase_le
      have hrem_ge : (gFun S₀ - 1) * (S_max.card - 1) ≤ T' - ∑ S ∈ C₂, baseFun S := by
        rw [hT'eq]; omega
      let d := C₂.gcd gFun
      have hd_dvd_rem : d ∣ (T' - ∑ S ∈ C₂, baseFun S) := by
        have hsum_le_T' : ∑ S ∈ C₂, baseFun S ≤ T' := by rw [hT'eq]; omega
        rw [← Int.natCast_dvd_natCast, Int.ofNat_sub hsum_le_T']
        have h1 : (d : ℤ) ∣ ∑ S ∈ C₂, (baseFun S : ℤ) -
            ∑ S ∈ C₂, ((lastIdx S - firstIdx S : ℕ) : ℤ) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.dvd_sum fun S hS ↦ ?_
          have hd_S : (d : ℤ) ∣ (gFun S : ℤ) := Int.natCast_dvd_natCast.mpr (Finset.gcd_dvd hS)
          have hmod_Z : (gFun S : ℤ) ∣ ((baseFun S : ℤ) - ((lastIdx S - firstIdx S : ℕ) : ℤ)) :=
            Int.ModEq.dvd (Int.natCast_modEq_iff.mpr (hbase_mod S hS).symm)
          exact dvd_trans hd_S hmod_Z
        have h2 : (d : ℤ) ∣ (lcmIcc n : ℤ) := by
          have hg_S₀ : d ∣ gFun S₀ := Finset.gcd_dvd hS₀
          have hS₀_sum : S₀.card ≤ ∑ S ∈ C₂, S.card :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hS₀
          have hS₀_le_n : S₀.card ≤ n :=
            le_trans hS₀_sum (le_trans (Nat.le_add_right _ _) hC_sum_split)
          exact Int.natCast_dvd_natCast.mpr (dvd_trans hg_S₀
            (dvd_lcmIcc (hgFun S₀ hS₀).1 (le_trans (hgFun S₀ hS₀).2.1 hS₀_le_n)))
        have hsum_eq_Z : (∑ S ∈ C₂, ((lastIdx S - firstIdx S : ℕ) : ℤ)) =
            (T' : ℤ) + (lcmIcc n : ℤ) := by
          have hcast := congrArg ((↑) : ℕ → ℤ) hsum_C2_t
          simpa only [Nat.cast_sum, Nat.cast_add] using hcast
        have hdiff_eq : (T' : ℤ) - ((∑ S ∈ C₂, baseFun S : ℕ) : ℤ) =
            -((∑ S ∈ C₂, (baseFun S : ℤ) - ∑ S ∈ C₂, ((lastIdx S - firstIdx S : ℕ) : ℤ)) +
              (lcmIcc n : ℤ)) := by
          rw [Nat.cast_sum, hsum_eq_Z]; ring
        rw [hdiff_eq]
        exact dvd_neg.mpr (dvd_add h1 h2)
      let N_rem := T' - ∑ S ∈ C₂, baseFun S
      obtain ⟨q, hq⟩ := multi_frob_finset C₂ gFun (fun S hS ↦ (hgFun S hS).1) S₀ hS₀
        S_max.card (fun S hS ↦ le_trans (hgFun S hS).2.1 (hS_max_ge S hS))
        N_rem hd_dvd_rem hrem_ge
      let lenFun : Finset (Fin n) → ℕ := fun S ↦
        if S ∈ C₂ then baseFun S + q S * gFun S else 0
      have hseg_ok : ∀ {S} (hS : S ∈ C_set), ∃ seg, IsWalk A (lenFun S)
          (w[firstIdx S]'(by have := hfirst_le hS; omega))
          (w[lastIdx S]'(by have := hlast_le hS; omega)) seg := by
        intro S hS
        by_cases h2 : S ∈ C₂
        · simp only [lenFun, h2, ↓reduceIte]
          have hge : (S.card - 1) ^ 2 + 1 ≤ baseFun S + q S * gFun S :=
            le_trans (hbase_ge S h2) (Nat.le_add_right _ _)
          have hmod : (baseFun S + q S * gFun S) % gFun S =
              (lastIdx S - firstIdx S) % gFun S := by
            rw [Nat.add_mul_mod_self_right, hbase_mod S h2]
          exact (hgFun S h2).2.2 _ hge hmod
        · have hC₁_mem : S ∈ C₁ := by
            have hp := hS_pos S hS
            refine Finset.mem_filter.mpr ⟨hS, ?_⟩
            by_contra hne; exact h2 (Finset.mem_filter.mpr ⟨hS, by omega⟩)
          simp only [lenFun, h2, ↓reduceIte]; exact hC₁_zero_walk hC₁_mem
      have hlen_ok : ∑ S ∈ C_set, lenFun S + (C_set.card - 1) = (n - 1) ^ 2 + 1 := by
        have hsum_C2 : ∑ S ∈ C₂, lenFun S = T' := by
          have h1 : ∑ S ∈ C₂, lenFun S =
              ∑ S ∈ C₂, baseFun S + ∑ S ∈ C₂, q S * gFun S := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun S hS ↦ by simp [lenFun, hS]
          have hsum_le_T' : ∑ S ∈ C₂, baseFun S ≤ T' := by rw [hT'eq]; omega
          rw [h1, hq, Nat.add_sub_of_le hsum_le_T']
        have hsum_C1 : ∑ S ∈ C₁, lenFun S = 0 := Finset.sum_eq_zero fun S hS ↦ by
          have hnot2 : S ∉ C₂ := Finset.disjoint_right.mp hdisj hS
          simp [lenFun, hnot2]
        rw [hunion, Finset.sum_union hdisj, hsum_C2, hsum_C1, Nat.add_zero, ← hunion, hT'_add]
      exact hassemble lenFun hseg_ok hlen_ok

private lemma powSucc_matrix_D2_pow_lcm {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) AddIdempSemiring.D2) :
    AddIdempSemiring.powSucc A ((n - 1) ^ 2) =
      AddIdempSemiring.powSucc A ((n - 1) ^ 2 + lcmIcc n) := by
  ext i j
  have hiff : (AddIdempSemiring.powSucc A ((n - 1) ^ 2)) i j = AddIdempSemiring.D2.one ↔
      (AddIdempSemiring.powSucc A ((n - 1) ^ 2 + lcmIcc n)) i j = AddIdempSemiring.D2.one := by
    rw [powSucc_apply_eq_one_iff A, powSucc_apply_eq_one_iff A,
      show (n - 1) ^ 2 + lcmIcc n + 1 = (n - 1) ^ 2 + 1 + lcmIcc n by omega]
    exact ⟨fun ⟨w, hw⟩ ↦ exists_walk_pump_lcmIcc A hn hw,
      fun ⟨w, hw⟩ ↦ exists_walk_contract_lcmIcc A hn hw⟩
  cases h1 : (AddIdempSemiring.powSucc A ((n - 1) ^ 2)) i j <;>
    cases h2 : (AddIdempSemiring.powSucc A ((n - 1) ^ 2 + lcmIcc n)) i j <;>
    simp_all

/-- For every integer `n ≥ 2`, the matrix ai-semiring $\mathbf{M}_n(D_2)$ satisfies the identity
$x^{(n-1)^2 + 1} \approx x^{(n-1)^2 + 1 + [n]}$. -/
theorem satisfiesEquation_matrix_D2_pow_lcm (n : ℕ) (hn : 2 ≤ n) :
    let _ : NeZero n := ⟨by omega⟩
    SatisfiesEquation (Matrix (Fin n) (Fin n) AddIdempSemiring.D2)
      (AddIdempSemiring.powSuccTerm (.var 0) ((n - 1) ^ 2))
      (AddIdempSemiring.powSuccTerm (.var 0) ((n - 1) ^ 2 + lcmIcc n)) := by
  dsimp only
  let _ : NeZero n := ⟨by omega⟩
  rw [satisfiesEquation_iff]
  intro v
  simp only [AddIdempSemiring.realize_powSuccTerm, Term.realize_var]
  exact powSucc_matrix_D2_pow_lcm hn (v 0)

/-! ### Wielandt Witness Matrix and Proposition 2.7 -/

/-- The $(n + 1) \times (n + 1)$ Wielandt matrix over `D2`, whose directed graph has edges
$i \to i + 1$ ($0 \le i < n$), $n - 1 \to 0$, and $n \to 0$. -/
@[expose] def wielandtMat (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) AddIdempSemiring.D2 :=
  Matrix.of fun i j ↦
    if (i.1 + 1 = j.1) ∨ (i.1 = n - 1 ∧ j.1 = 0) ∨ (i.1 = n ∧ j.1 = 0) then
      AddIdempSemiring.D2.one
    else
      AddIdempSemiring.D2.zero

/-- Definitional equality for `wielandtMat`. -/
theorem wielandtMat_def (n : ℕ) :
    wielandtMat n = Matrix.of fun i j ↦
      if (i.1 + 1 = j.1) ∨ (i.1 = n - 1 ∧ j.1 = 0) ∨ (i.1 = n ∧ j.1 = 0) then
        AddIdempSemiring.D2.one
      else
        AddIdempSemiring.D2.zero := rfl

/-- Entry `(i, j)` of `wielandtMat n`. -/
@[simp] theorem wielandtMat_apply (n : ℕ) (i j : Fin (n + 1)) :
    wielandtMat n i j =
      if (i.1 + 1 = j.1) ∨ (i.1 = n - 1 ∧ j.1 = 0) ∨ (i.1 = n ∧ j.1 = 0) then
        AddIdempSemiring.D2.one
      else
        AddIdempSemiring.D2.zero := rfl

private lemma wielandtMat_walk_invariant {n L : ℕ} (hn : 2 ≤ n)
    {i j : Fin (n + 1)} {w : List (Fin (n + 1))} (hw : IsWalk (wielandtMat n) L i j w) :
    ∃ a b : ℕ, j.1 + a * n + b * (n + 1) = i.1 + L := by
  induction L generalizing j w with
  | zero =>
    have hij : i = j := (isWalk_getElem_zero hw (by have := isWalk_length hw; omega)).symm.trans
      (isWalk_getElem_last hw (by have := isWalk_length hw; omega))
    subst hij; exact ⟨0, 0, by simp⟩
  | succ L ih =>
    have hlen := isWalk_length hw
    let k := w[L]'(by omega)
    obtain ⟨a, b, hab⟩ := ih (isWalk_take hw L (by omega))
    have hkj : wielandtMat n k j = AddIdempSemiring.D2.one := by
      simpa only [k, isWalk_getElem_last hw (by omega)] using isWalk_step hw L (by omega)
    rw [wielandtMat_apply] at hkj
    split_ifs at hkj with hcond
    rcases hcond with h1 | ⟨h2a, h2b⟩ | ⟨h3a, h3b⟩
    · exact ⟨a, b, by omega⟩
    · exact ⟨a + 1, b, by zify [show 1 ≤ n by omega] at h2a hab ⊢; linarith⟩
    · exact ⟨a, b + 1, by zify [show 1 ≤ n by omega] at h3a hab ⊢; linarith⟩

private lemma wielandtMat_path_zero_to (n : ℕ) :
    ∀ m (hm : m ≤ n), ∃ w, IsWalk (wielandtMat n) m ⟨0, by omega⟩ ⟨m, by omega⟩ w
  | 0, _ => ⟨[⟨0, by omega⟩], isWalk_refl _ _⟩
  | m + 1, hm => by
    obtain ⟨w, hw⟩ := wielandtMat_path_zero_to n m (by omega)
    have hedge : wielandtMat n ⟨m, by omega⟩ ⟨m + 1, by omega⟩ = AddIdempSemiring.D2.one := by simp
    exact ⟨w ++ [⟨m, by omega⟩, ⟨m + 1, by omega⟩].tail, isWalk_append hw (isWalk_single hedge)⟩

private lemma wielandtMat_cycle_n {n : ℕ} (hn : 2 ≤ n) :
    ∃ w, IsWalk (wielandtMat n) n ⟨0, by omega⟩ ⟨0, by omega⟩ w := by
  obtain ⟨w, hw⟩ := wielandtMat_path_zero_to n (n - 1) (by omega)
  have hedge : wielandtMat n ⟨n - 1, by omega⟩ ⟨0, by omega⟩ = AddIdempSemiring.D2.one := by simp
  have happ := isWalk_append hw (isWalk_single hedge)
  rw [show n - 1 + 1 = n by omega] at happ
  exact ⟨_, happ⟩

private lemma wielandtMat_cycle_succ {n : ℕ} (hn : 2 ≤ n) :
    ∃ w, IsWalk (wielandtMat n) (n + 1) ⟨0, by omega⟩ ⟨0, by omega⟩ w := by
  obtain ⟨w, hw⟩ := wielandtMat_path_zero_to n n le_rfl
  have hedge : wielandtMat n ⟨n, by omega⟩ ⟨0, by omega⟩ = AddIdempSemiring.D2.one := by simp
  exact ⟨_, isWalk_append hw (isWalk_single hedge)⟩

/-- For every integer `n ≥ 2`, the $(n + 1) \times (n + 1)$ Wielandt matrix violates the identity
$x^{(n-1)^2 + 1} \approx x^{(n-1)^2 + 1 + [n]}$. -/
theorem powSucc_wielandtMat_ne (n : ℕ) (hn : 2 ≤ n) :
    AddIdempSemiring.powSucc (wielandtMat n) ((n - 1) ^ 2) ≠
      AddIdempSemiring.powSucc (wielandtMat n) ((n - 1) ^ 2 + lcmIcc n) := by
  by_cases hn2 : n = 2
  · subst hn2; decide
  · have hn3 : 3 ≤ n := by omega
    let i₀ : Fin (n + 1) := ⟨0, by omega⟩
    let j₃ : Fin (n + 1) := ⟨3, by omega⟩
    intro heq
    have h1 : (AddIdempSemiring.powSucc (wielandtMat n) ((n - 1) ^ 2)) i₀ j₃ ≠
        AddIdempSemiring.D2.one := by
      rw [ne_eq, powSucc_apply_eq_one_iff (wielandtMat n) ((n - 1) ^ 2) i₀ j₃]
      rintro ⟨w, hw⟩
      obtain ⟨a, b, hab⟩ := wielandtMat_walk_invariant hn hw
      have hi0 : (i₀ : ℕ) = 0 := rfl
      have hj3 : (j₃ : ℕ) = 3 := rfl
      rw [hi0, hj3] at hab
      have hsq' : (n - 1) ^ 2 = (n - 1) * (n - 1) := sq (n - 1)
      rw [hsq'] at hab
      have hge2 : 2 ≤ (n - 1) * (n - 1) := by nlinarith
      have hsub1 : a * n + b * (n + 1) + 2 = (n - 1) * (n - 1) := by omega
      have h_ab_ub : a + b ≤ n - 3 := by
        by_contra hlt; push Not at hlt
        have h1' : (n - 2) * n ≤ (a + b) * n := Nat.mul_le_mul_right n (by omega)
        have h2' : (a + b) * n ≤ a * n + b * (n + 1) := by nlinarith
        have h3' : (n - 1) * (n - 1) < (n - 2) * n + 2 := by
          have : (n - 1) * (n - 1) = (n - 2) * n + 1 := by
            have hn2' : n - 1 = (n - 2) + 1 := by omega
            have hn0' : n = (n - 2) + 2 := by omega
            calc (n - 1) * (n - 1) = ((n - 2) + 1) * ((n - 2) + 1) := by rw [hn2']
              _ = (n - 2) * ((n - 2) + 2) + 1 := by ring
              _ = (n - 2) * n + 1 := by rw [← hn0']
          omega
        omega
      have hmax : a * n + b * (n + 1) ≤ (n - 3) * (n + 1) := by nlinarith
      have hmin : (n - 3) * (n + 1) + 2 < (n - 1) * (n - 1) := by
        have : (n - 1) * (n - 1) = (n - 3) * (n + 1) + 4 := by
          have hn1' : n - 1 = (n - 3) + 2 := by omega
          have hn0' : n + 1 = (n - 3) + 4 := by omega
          calc (n - 1) * (n - 1) = ((n - 3) + 2) * ((n - 3) + 2) := by rw [hn1']
            _ = (n - 3) * ((n - 3) + 4) + 4 := by ring
            _ = (n - 3) * (n + 1) + 4 := by rw [← hn0']
        omega
      omega
    have h2 : (AddIdempSemiring.powSucc (wielandtMat n) ((n - 1) ^ 2 + lcmIcc n)) i₀ j₃ =
        AddIdempSemiring.D2.one := by
      rw [powSucc_apply_eq_one_iff (wielandtMat n) ((n - 1) ^ 2 + lcmIcc n) i₀ j₃]
      rw [show (n - 1) ^ 2 + lcmIcc n + 1 = (n - 1) ^ 2 + 1 + lcmIcc n by omega]
      have hmul := mul_pred_le_lcmIcc hn3
      have hcop : Nat.Coprime n (n + 1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right n)
      have hsq : 2 ≤ (n - 1) ^ 2 := by
        have : 2 ≤ n - 1 := by omega
        calc 2 ≤ (n - 1) * (n - 1) := by nlinarith
          _ = (n - 1) ^ 2 := (sq (n - 1)).symm
      have hrem_ge : (n / 1 - 1) * ((n + 1) / 1 - 1) * 1 ≤ (n - 1) ^ 2 + 1 + lcmIcc n - 3 := by
        simp only [Nat.div_one, mul_one, Nat.add_sub_cancel]
        have h_eq : (n - 1) * n = n * (n - 1) := Nat.mul_comm _ _
        omega
      obtain ⟨a, b, hab⟩ := nat_frob_lin_comb (by omega : 1 ≤ n) (by omega : 1 ≤ n + 1)
        (Nat.coprime_iff_gcd_eq_one.mp hcop).symm (one_dvd _) hrem_ge
      obtain ⟨wn, hwn⟩ := wielandtMat_cycle_n hn
      obtain ⟨ws, hws⟩ := wielandtMat_cycle_succ hn
      obtain ⟨wa, hwa, _⟩ := isWalk_repeatClosed hwn a
      obtain ⟨wb, hwb, _⟩ := isWalk_repeatClosed hws b
      obtain ⟨wp, hwp⟩ := wielandtMat_path_zero_to n 3 (by omega)
      have hfull := isWalk_append (isWalk_append hwa hwb) hwp
      have hlen_tot : a * n + b * (n + 1) + 3 = (n - 1) ^ 2 + 1 + lcmIcc n := by
        have hab' : a * n + b * (n + 1) = (n - 1) ^ 2 + 1 + lcmIcc n - 3 := hab
        omega
      rw [hlen_tot] at hfull
      exact ⟨_, hfull⟩
    exact h1 (congrFun (congrFun heq i₀) j₃ ▸ h2)

/-- **Proposition 2.7**: Over the two-element distributive-lattice
ai-semiring `D2`, the matrix varieties form an infinite strictly ascending chain
$\mathsf{V}(D_2) \subset \mathsf{V}(\mathbf{M}_2(D_2)) \subset \cdots \subset
\mathsf{V}(\mathbf{M}_n(D_2)) \subset \mathsf{V}(\mathbf{M}_{n+1}(D_2)) \subset \cdots$. -/
theorem variety_matrix_D2_strict_chain :
    AddIdempSemiring.variety AddIdempSemiring.D2 ⊂
      AddIdempSemiring.variety (Matrix (Fin 2) (Fin 2) AddIdempSemiring.D2) ∧
    ∀ (n : ℕ) (hn : 2 ≤ n),
      let _ : NeZero n := ⟨by omega⟩
      AddIdempSemiring.variety (Matrix (Fin n) (Fin n) AddIdempSemiring.D2) ⊂
        AddIdempSemiring.variety (Matrix (Fin (n + 1)) (Fin (n + 1)) AddIdempSemiring.D2) := by
  refine ⟨AddIdempSemiring.variety_D2_ssubset_matrix_two, fun n hn ↦ ?_⟩
  dsimp only
  let _ : NeZero n := ⟨by omega⟩
  rw [ssubset_iff_subset_ne]
  refine ⟨AddIdempSemiring.variety_matrix_succ_subset n AddIdempSemiring.D2, fun heq ↦ ?_⟩
  have hmem : AddIdempSemiring.bundled (Matrix (Fin (n + 1)) (Fin (n + 1)) AddIdempSemiring.D2) ∈
      AddIdempSemiring.variety (Matrix (Fin (n + 1)) (Fin (n + 1)) AddIdempSemiring.D2) :=
    AddIdempSemiring.mem_variety_iff.mpr fun _ h ↦ h
  rw [← heq, AddIdempSemiring.mem_variety_iff] at hmem
  have hsat := hmem ⟨1, AddIdempSemiring.powSuccTerm (.var 0) ((n - 1) ^ 2),
      AddIdempSemiring.powSuccTerm (.var 0) ((n - 1) ^ 2 + lcmIcc n)⟩ (by
    rw [satisfiesEquation_iff]
    intro v
    simp only [AddIdempSemiring.realize_powSuccTerm, Term.realize_var]
    exact powSucc_matrix_D2_pow_lcm hn (v 0))
  rw [satisfiesEquation_iff] at hsat
  have hreal := hsat fun _ ↦ wielandtMat n
  change FirstOrder.Language.Term.realize (fun _ ↦ wielandtMat n)
      (AddIdempSemiring.powSuccTerm (.var 0) ((n - 1) ^ 2)) =
    FirstOrder.Language.Term.realize (fun _ ↦ wielandtMat n)
      (AddIdempSemiring.powSuccTerm (.var 0) ((n - 1) ^ 2 + lcmIcc n)) at hreal
  simp only [AddIdempSemiring.realize_powSuccTerm, Term.realize_var] at hreal
  exact powSucc_wielandtMat_ne n hn hreal

end Papers.arxiv_2607_09677
