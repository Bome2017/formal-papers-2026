module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gang Chen, Wenhua Zhao, "An affirmative
   answer to a question on connectivity of p-subgroup posets with irreducible characters",
   arXiv:2602.13354v1, https://arxiv.org/abs/2602.13354. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_13354.SubgroupCharPoset

/-!
# Chain Connectivity of $\Gamma_{p,e}(G)$ (Theorems 2.1 and 2.2)

This module proves the induction–restriction constituent existence bridges and the two main
chain-connectivity theorems of `arXiv:2602.13354v1`:

* `exists_irr_above_of_le` and `exists_irr_below_of_le`: for $K \le H \le G$, every irreducible
  character of $K$ appears in the restriction of some irreducible character of $H$, and every
  irreducible character of $H$ restricts to contain some irreducible character of $K$.
* **Theorem 2.1 (`An_affirmative_answer.tex:272-274`,
  `connectedInPoset_of_charInner_inf_ne_zero`)**: for a finite $p$-group $G$,
  $H, K \in \mathcal{S}_{p,e}(G)$, $\alpha \in \mathrm{Irr}(H)$, and $\beta \in \mathrm{Irr}(K)$
  with $[\alpha_{H \cap K}, \beta_{H \cap K}] \ne 0$, the pairs $(H, \alpha)$ and $(K, \beta)$
  are connected in $\Gamma_{p,e}(G)$.
* **Theorem 2.2 (`An_affirmative_answer.tex:297-299`,
  `connectedInPoset_of_chain_charInner_iInf_ne_zero`)**: for a finite $p$-group $G$ and
  $L_0, L_1, \dots, L_{n+1} \in \mathcal{S}_{p,e}(G)$ with $K_{n+1} = \bigcap_{i=0}^{n+1} L_i$,
  if $\alpha_0 \in \mathrm{Irr}(L_0)$ and $\alpha_{n+1} \in \mathrm{Irr}(L_{n+1})$ satisfy
  $[(\alpha_0)_{K_{n+1}}, (\alpha_{n+1})_{K_{n+1}}] \ne 0$, then $(L_0, \alpha_0)$ is connected
  with $(L_{n+1}, \alpha_{n+1})$ in $\Gamma_{p,e}(G)$.

## Source correspondence

* Theorems 2.1 and 2.2 in `An_affirmative_answer.tex` (Section 2, lines 272–341).

## Formalization notes

* Section 1 of `arXiv:2602.13354v1` (lines 225–228) introduces $G$ as an arbitrary finite group,
  and Theorems 2.1 (`An_affirmative_answer.tex:273`) and 2.2 (`An_affirmative_answer.tex:298`) omit
  the local hypothesis that $G$ is a finite $p$-group (`IsPGroup p G`), which is explicitly assumed
  in Lemma 2.1 (line 263) and Theorem 2.3 (line 350) and used in the proof step
  `(H, \alpha) \le (G, \omega) \ge (K, \beta)` (line 286). See `README.md#formalization-notes`
  and `Papers/arxiv_2602_13354/Witnesses.lean` for compiling counterexamples on `DihedralGroup 3`.
-/

public section

namespace Papers.arxiv_2602_13354

open TauCeti

universe u

section InductionRestrictionBridges

variable {G : Type u} [Group G] [Finite G]

/-- Induction–restriction constituent existence: if `K ≤ H ≤ G` and `β ∈ Irr(K)`, there exists
`α ∈ Irr(H)` such that `charInner (α ∘ Subgroup.inclusion hKH) β ≠ 0`. -/
theorem exists_irr_above_of_le {K H : Subgroup G} (hKH : K ≤ H)
    {β : ↥K → ℂ} (hβ : β ∈ TauCeti.irreducibleCharacters ℂ ↥K) :
    ∃ α ∈ TauCeti.irreducibleCharacters ℂ ↥H,
      charInner (α ∘ Subgroup.inclusion hKH) β ≠ 0 := by
  let _ : Fintype ↥K := Fintype.ofFinite _
  obtain ⟨B, hB_simple, hB_char⟩ := exists_simple_fdRep_of_mem_irr hβ
  let K_sub : Subgroup ↥H := K.subgroupOf H
  let _ : Fintype ↥K_sub := Fintype.ofFinite _
  let eK : ↥K_sub ≃* ↥K := Subgroup.subgroupOfEquivOfLe hKH
  let B_sub : FDRep ℂ ↥K_sub := resFDRepHom eK.toMonoidHom B
  let IndB : FDRep ℂ ↥H := TauCeti.indFDRep B_sub
  have hB_pos : 0 < Module.finrank ℂ B := finrank_pos_of_simple B
  have hBsub_pos : 0 < Module.finrank ℂ B_sub := by
    rw [finrank_resFDRepHom]
    exact hB_pos
  have hInd_pos : 0 < Module.finrank ℂ IndB := by
    have hfin := LinearEquiv.finrank_eq (TauCeti.indFDRepForgetEquiv B_sub).toLinearEquiv
    have hfin' := TauCeti.Rep.finrank_ind.{0, u, 0}
      ((CategoryTheory.forget₂ (FDRep ℂ ↥K_sub) (Rep.{0, 0, u} ℂ ↥K_sub)).obj B_sub)
    change Module.finrank ℂ
      ((CategoryTheory.forget₂ (FDRep ℂ ↥H) (Rep.{0, 0, u} ℂ ↥H)).obj IndB) = _ at hfin
    change 0 < Module.finrank ℂ
      ((CategoryTheory.forget₂ (FDRep ℂ ↥H) (Rep.{0, 0, u} ℂ ↥H)).obj IndB)
    rw [hfin, hfin']
    exact Nat.mul_pos (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite) hBsub_pos
  obtain ⟨α, hα_irr, _⟩ := exists_mem_irr_charInner_ne_zero_of_fdRep IndB hInd_pos
  obtain ⟨A, -, hA_char⟩ := exists_simple_fdRep_of_mem_irr hα_irr
  have hInd_A : charInner IndB.character A.character ≠ 0 := by
    rwa [hA_char]
  have hfrob := charInner_indFDRep_eq_res K_sub B_sub A
  rw [hfrob, charInner_ne_zero_symm] at hInd_A
  refine ⟨α, hα_irr, ?_⟩
  have hcard : Nat.card ↥K = Nat.card ↥K_sub := Nat.card_congr eK.toEquiv.symm
  rw [charInner_apply] at hInd_A ⊢
  rw [hcard]
  have hsum :
      (∑ k : ↥K, (α ∘ Subgroup.inclusion hKH) k * starRingEnd ℂ (β k)) =
        (∑ x : ↥K_sub, (A.character ∘ K_sub.subtype) x * starRingEnd ℂ (B_sub.character x)) := by
    refine (Fintype.sum_equiv eK.toEquiv _ _ fun x ↦ ?_).symm
    rw [Function.comp_apply, character_resFDRepHom, Function.comp_apply, hB_char,
      Function.comp_apply, hA_char]
    congr 1
  rw [hsum]
  exact hInd_A

/-- Restriction constituent existence: if `K ≤ H ≤ G` and `α ∈ Irr(H)`, there exists `β ∈ Irr(K)`
such that `charInner (α ∘ Subgroup.inclusion hKH) β ≠ 0`. -/
theorem exists_irr_below_of_le {K H : Subgroup G} (hKH : K ≤ H)
    {α : ↥H → ℂ} (hα : α ∈ TauCeti.irreducibleCharacters ℂ ↥H) :
    ∃ β ∈ TauCeti.irreducibleCharacters ℂ ↥K,
      charInner (α ∘ Subgroup.inclusion hKH) β ≠ 0 := by
  obtain ⟨A, hA_simple, hA_char⟩ := exists_simple_fdRep_of_mem_irr hα
  let A_K : FDRep ℂ ↥K := resFDRepHom (Subgroup.inclusion hKH) A
  have hA_pos : 0 < Module.finrank ℂ A := finrank_pos_of_simple A
  have hAK_pos : 0 < Module.finrank ℂ A_K := by
    rw [finrank_resFDRepHom]
    exact hA_pos
  obtain ⟨β, hβ_irr, hAK_β⟩ := exists_mem_irr_charInner_ne_zero_of_fdRep A_K hAK_pos
  refine ⟨β, hβ_irr, ?_⟩
  rw [character_resFDRepHom, hA_char] at hAK_β
  exact hAK_β

end InductionRestrictionBridges

section ChainConnectivity

variable {p e : ℕ} {G : Type u} [Group G] [Finite G]

/-- **Theorem 2.1 (`An_affirmative_answer.tex:272-274`)**: Let $G$ be a finite $p$-group,
$H, K \in \mathcal{S}_{p,e}(G)$, $\alpha \in \mathrm{Irr}(H)$, and $\beta \in \mathrm{Irr}(K)$
such that $[\alpha_{H \cap K}, \beta_{H \cap K}] \ne 0$. Then $(H, \alpha)$ is connected with
$(K, \beta)$ in $\Gamma_{p,e}(G)$. -/
theorem connectedInPoset_of_charInner_inf_ne_zero (hG : IsPGroup p G)
    {H K : Subgroup G} (hH : H ∈ subgroupsAbove p e G) (hK : K ∈ subgroupsAbove p e G)
    {α : ↥H → ℂ} (hα : α ∈ TauCeti.irreducibleCharacters ℂ ↥H)
    {β : ↥K → ℂ} (hβ : β ∈ TauCeti.irreducibleCharacters ℂ ↥K)
    (hinf : charInner (α ∘ Subgroup.inclusion (inf_le_left : H ⊓ K ≤ H))
      (β ∘ Subgroup.inclusion (inf_le_right : H ⊓ K ≤ K)) ≠ 0) :
    ConnectedInPoset ⟨H, α, hH, hα⟩ ⟨K, β, hK, hβ⟩ := by
  have hG_mem : (⊤ : Subgroup G) ∈ subgroupsAbove p e G := by
    refine mem_subgroupsAbove_iff.mpr ⟨hG.to_subgroup ⊤, ?_⟩
    rw [Subgroup.card_top]
    exact lt_of_lt_of_le (mem_subgroupsAbove_iff.mp hH).2
      (Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card H))
  obtain ⟨A, -, hA_char⟩ := exists_simple_fdRep_of_mem_irr hα
  obtain ⟨B, -, hB_char⟩ := exists_simple_fdRep_of_mem_irr hβ
  have hinf' : charInner (A.character ∘ Subgroup.inclusion (inf_le_left : H ⊓ K ≤ H))
      (B.character ∘ Subgroup.inclusion (inf_le_right : H ⊓ K ≤ K)) ≠ 0 := by
    rwa [hA_char, hB_char]
  have hind_ne :
      charInner ((TauCeti.indFDRep A).character ∘ K.subtype) B.character ≠ 0 :=
    charInner_res_ind_ne_zero_of_charInner_inf_ne_zero A B hinf'
  let embTop : G ≃* ↥(⊤ : Subgroup G) := Subgroup.topEquiv.symm
  let V_top : FDRep ℂ ↥(⊤ : Subgroup G) := resFDRepHom embTop.symm.toMonoidHom (TauCeti.indFDRep A)
  have hK_top : K ≤ (⊤ : Subgroup G) := le_top
  have hH_top : H ≤ (⊤ : Subgroup G) := le_top
  have hres_K : V_top.character ∘ Subgroup.inclusion hK_top =
      (TauCeti.indFDRep A).character ∘ K.subtype := by
    ext k
    rw [Function.comp_apply, character_resFDRepHom, Function.comp_apply]
    rfl
  have hV_top_β : charInner (V_top.character ∘ Subgroup.inclusion hK_top) β ≠ 0 := by
    rw [hres_K, ← hB_char]
    exact hind_ne
  obtain ⟨ω, hω_irr, hVω, hωB⟩ :=
    exists_intermediate_constituent hK_top V_top hV_top_β
  obtain ⟨W_ω, -, hW_ω⟩ := exists_simple_fdRep_of_mem_irr hω_irr
  have hres_H' : (resFDRepHom embTop.toMonoidHom W_ω).character ∘ H.subtype =
      ω ∘ Subgroup.inclusion hH_top := by
    ext h
    rw [Function.comp_apply, character_resFDRepHom, Function.comp_apply, hW_ω]
    rfl
  have hω_top : charInner (ω ∘ Subgroup.inclusion hH_top) α ≠ 0 := by
    rw [← hres_H', ← hA_char, ← charInner_ne_zero_symm, ← charInner_indFDRep_eq_res]
    have heq_inner : charInner (TauCeti.indFDRep A).character
        (resFDRepHom embTop.toMonoidHom W_ω).character =
        charInner V_top.character W_ω.character := by
      let _ : Fintype G := Fintype.ofFinite G
      let _ : Fintype ↥(⊤ : Subgroup G) := Fintype.ofFinite _
      rw [charInner_apply, charInner_apply]
      have hcard : Nat.card ↥(⊤ : Subgroup G) = Nat.card G :=
        Nat.card_congr Subgroup.topEquiv.toEquiv
      rw [hcard]
      congr 1
      refine Fintype.sum_equiv embTop.toEquiv _ _ fun g ↦ ?_
      rw [character_resFDRepHom, Function.comp_apply, character_resFDRepHom, Function.comp_apply]
      rfl
    rw [heq_inner, hW_ω]
    exact hVω
  let z : SubgroupCharPoset p e G := ⟨⊤, ω, hG_mem, hω_irr⟩
  have hxz : (⟨H, α, hH, hα⟩ : SubgroupCharPoset p e G) ≤ z := ⟨hH_top, hω_top⟩
  have hyz : (⟨K, β, hK, hβ⟩ : SubgroupCharPoset p e G) ≤ z := ⟨hK_top, hωB⟩
  exact (connectedInPoset_of_le hxz).trans (connectedInPoset_of_ge hyz)

/-- **Theorem 2.2 (`An_affirmative_answer.tex:297-299`)**: Let $G$ be a finite $p$-group and
$L_0, L_1, \dots, L_{n+1} \in \mathcal{S}_{p,e}(G)$. Set $K_{n+1} = \bigcap_{i=0}^{n+1} L_i$.
If $\alpha_0 \in \mathrm{Irr}(L_0)$ and $\alpha_{n+1} \in \mathrm{Irr}(L_{n+1})$ satisfy
$[(\alpha_0)_{K_{n+1}}, (\alpha_{n+1})_{K_{n+1}}] \ne 0$, then $(L_0, \alpha_0)$ is connected
with $(L_{n+1}, \alpha_{n+1})$ in $\Gamma_{p,e}(G)$. -/
theorem connectedInPoset_of_chain_charInner_iInf_ne_zero (hG : IsPGroup p G)
    (n : ℕ) (L : Fin (n + 2) → Subgroup G)
    (hL : ∀ j : Fin (n + 2), L j ∈ subgroupsAbove p e G)
    {α₀ : ↥(L 0) → ℂ} (hα₀ : α₀ ∈ TauCeti.irreducibleCharacters ℂ ↥(L 0))
    {α_last : ↥(L (Fin.last (n + 1))) → ℂ}
    (hα_last : α_last ∈ TauCeti.irreducibleCharacters ℂ ↥(L (Fin.last (n + 1))))
    (hinf : charInner
      (α₀ ∘ Subgroup.inclusion (iInf_le L 0 : (⨅ i, L i) ≤ L 0))
      (α_last ∘ Subgroup.inclusion
        (iInf_le L (Fin.last (n + 1)) : (⨅ i, L i) ≤ L (Fin.last (n + 1)))) ≠ 0) :
    ConnectedInPoset ⟨L 0, α₀, hL 0, hα₀⟩
      ⟨L (Fin.last (n + 1)), α_last, hL (Fin.last (n + 1)), hα_last⟩ := by
  induction n with
  | zero =>
      have hinf_le_K : (⨅ i : Fin 2, L i) ≤ L 0 ⊓ L (Fin.last 1) :=
        le_inf (iInf_le L 0) (iInf_le L (Fin.last 1))
      obtain ⟨A₀, -, hA₀⟩ := exists_simple_fdRep_of_mem_irr hα₀
      obtain ⟨A₁, -, hA₁⟩ := exists_simple_fdRep_of_mem_irr hα_last
      have hres₀ : A₀.character ∘ Subgroup.inclusion (iInf_le L 0 : (⨅ i, L i) ≤ L 0) =
          (resFDRepHom (Subgroup.inclusion hinf_le_K)
            (resFDRepHom (Subgroup.inclusion (inf_le_left : L 0 ⊓ L (Fin.last 1) ≤ L 0))
              A₀)).character := by
        ext k
        rw [Function.comp_apply, character_resFDRepHom, Function.comp_apply,
          character_resFDRepHom, Function.comp_apply]
        rfl
      have hres₁ :
          A₁.character ∘ Subgroup.inclusion
            (iInf_le L (Fin.last (0 + 1)) : (⨅ i, L i) ≤ L (Fin.last (0 + 1))) =
          (resFDRepHom (Subgroup.inclusion hinf_le_K)
            (resFDRepHom
              (Subgroup.inclusion (inf_le_right : L 0 ⊓ L (Fin.last 1) ≤ L (Fin.last 1)))
              A₁)).character := by
        ext k
        rw [Function.comp_apply, character_resFDRepHom, Function.comp_apply,
          character_resFDRepHom, Function.comp_apply]
        rfl
      have hinf_A : charInner
          (A₀.character ∘ Subgroup.inclusion (iInf_le L 0 : (⨅ i, L i) ≤ L 0))
          (A₁.character ∘ Subgroup.inclusion
            (iInf_le L (Fin.last (0 + 1)) : (⨅ i, L i) ≤ L (Fin.last (0 + 1)))) ≠ 0 := by
        rwa [hA₀, hA₁]
      rw [hres₀, hres₁] at hinf_A
      obtain ⟨γ, hγ_irr, hγ₀, hγ₁⟩ := exists_common_constituent_of_charInner_fdRep_ne_zero
        (resFDRepHom (Subgroup.inclusion hinf_le_K)
          (resFDRepHom (Subgroup.inclusion (inf_le_left : L 0 ⊓ L (Fin.last 1) ≤ L 0)) A₀))
        (resFDRepHom (Subgroup.inclusion hinf_le_K)
          (resFDRepHom
            (Subgroup.inclusion (inf_le_right : L 0 ⊓ L (Fin.last 1) ≤ L (Fin.last 1))) A₁))
        hinf_A
      have hinf_pair : charInner
          (α₀ ∘ Subgroup.inclusion (inf_le_left : L 0 ⊓ L (Fin.last 1) ≤ L 0))
          (α_last ∘ Subgroup.inclusion
            (inf_le_right : L 0 ⊓ L (Fin.last 1) ≤ L (Fin.last 1))) ≠ 0 := by
        have hK_eq_inf : L 0 ⊓ L (Fin.last 1) = ⨅ i : Fin 2, L i := by
          refine le_antisymm (le_iInf fun i ↦ ?_) hinf_le_K
          fin_cases i
          · exact inf_le_left
          · exact inf_le_right
        let eK : ↥(L 0 ⊓ L (Fin.last 1)) ≃* ↥(⨅ i : Fin 2, L i) :=
          { toFun := fun k ↦ ⟨k.1, hK_eq_inf ▸ k.2⟩
            invFun := fun k ↦ ⟨k.1, hK_eq_inf.symm ▸ k.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl
            map_mul' := fun _ _ ↦ rfl }
        let γ' : ↥(L 0 ⊓ L (Fin.last 1)) → ℂ := γ ∘ eK
        have hγ'_irr : γ' ∈ TauCeti.irreducibleCharacters ℂ ↥(L 0 ⊓ L (Fin.last 1)) :=
          comp_mem_irr_of_mulEquiv eK hγ_irr
        let _ : Fintype ↥(L 0 ⊓ L (Fin.last 1)) := Fintype.ofFinite _
        let _ : Fintype ↥(⨅ i : Fin 2, L i) := Fintype.ofFinite _
        have hcard : Nat.card ↥(L 0 ⊓ L (Fin.last 1)) = Nat.card ↥(⨅ i : Fin 2, L i) :=
          Nat.card_congr eK.toEquiv
        have hγ'₀ : charInner
            (resFDRepHom (Subgroup.inclusion (inf_le_left : L 0 ⊓ L (Fin.last 1) ≤ L 0))
              A₀).character γ' ≠ 0 := by
          rw [charInner_apply, hcard]
          rw [charInner_apply] at hγ₀
          have hs :
              (∑ k : ↥(L 0 ⊓ L (Fin.last 1)),
                (resFDRepHom (Subgroup.inclusion (inf_le_left : L 0 ⊓ L (Fin.last 1) ≤ L 0))
                  A₀).character k * starRingEnd ℂ (γ' k)) =
              (∑ x : ↥(⨅ i : Fin 2, L i),
                (resFDRepHom (Subgroup.inclusion hinf_le_K)
                  (resFDRepHom (Subgroup.inclusion (inf_le_left : L 0 ⊓ L (Fin.last 1) ≤ L 0))
                    A₀)).character x * starRingEnd ℂ (γ x)) := by
            refine Fintype.sum_equiv eK.toEquiv _ _ fun k ↦ ?_
            rw [character_resFDRepHom, Function.comp_apply, character_resFDRepHom,
              Function.comp_apply, character_resFDRepHom, Function.comp_apply]
            rfl
          rw [hs]
          exact hγ₀
        have hγ'₁ : charInner
            (resFDRepHom
              (Subgroup.inclusion (inf_le_right : L 0 ⊓ L (Fin.last 1) ≤ L (Fin.last 1)))
              A₁).character γ' ≠ 0 := by
          rw [charInner_apply, hcard]
          rw [charInner_apply] at hγ₁
          have hs :
              (∑ k : ↥(L 0 ⊓ L (Fin.last 1)),
                (resFDRepHom
                  (Subgroup.inclusion (inf_le_right : L 0 ⊓ L (Fin.last 1) ≤ L (Fin.last 1)))
                  A₁).character k * starRingEnd ℂ (γ' k)) =
              (∑ x : ↥(⨅ i : Fin 2, L i),
                (resFDRepHom (Subgroup.inclusion hinf_le_K)
                  (resFDRepHom
                    (Subgroup.inclusion (inf_le_right : L 0 ⊓ L (Fin.last 1) ≤ L (Fin.last 1)))
                    A₁)).character x * starRingEnd ℂ (γ x)) := by
            refine Fintype.sum_equiv eK.toEquiv _ _ fun k ↦ ?_
            rw [character_resFDRepHom, Function.comp_apply, character_resFDRepHom,
              Function.comp_apply, character_resFDRepHom, Function.comp_apply]
            rfl
          rw [hs]
          exact hγ₁
        have hcommon := charInner_fdRep_ne_zero_of_common_constituent
          (resFDRepHom (Subgroup.inclusion (inf_le_left : L 0 ⊓ L (Fin.last 1) ≤ L 0)) A₀)
          (resFDRepHom
            (Subgroup.inclusion (inf_le_right : L 0 ⊓ L (Fin.last 1) ≤ L (Fin.last 1))) A₁)
          hγ'_irr hγ'₀ hγ'₁
        have h1 : (resFDRepHom (Subgroup.inclusion (inf_le_left : L 0 ⊓ L (Fin.last 1) ≤ L 0))
            A₀).character = α₀ ∘ Subgroup.inclusion (inf_le_left : L 0 ⊓ L (Fin.last 1) ≤ L 0) := by
          ext k; rw [character_resFDRepHom, Function.comp_apply, hA₀]; rfl
        have h2 : (resFDRepHom
            (Subgroup.inclusion (inf_le_right : L 0 ⊓ L (Fin.last 1) ≤ L (Fin.last 1)))
            A₁).character =
            α_last ∘ Subgroup.inclusion (inf_le_right : L 0 ⊓ L (Fin.last 1) ≤ L (Fin.last 1)) := by
          ext k; rw [character_resFDRepHom, Function.comp_apply, hA₁]; rfl
        rwa [h1, h2] at hcommon
      exact connectedInPoset_of_charInner_inf_ne_zero hG (hL 0) (hL (Fin.last 1))
        hα₀ hα_last hinf_pair
  | succ m ih =>
      let L' : Fin (m + 2) → Subgroup G := fun j ↦ L j.castSucc
      let prevIdx : Fin (m + 3) := (Fin.last (m + 1)).castSucc
      let K_next : Subgroup G := ⨅ i : Fin (m + 3), L i
      let K_prev : Subgroup G := ⨅ j : Fin (m + 2), L' j
      let M : Subgroup G := L prevIdx ⊓ L (Fin.last (m + 2))
      have hK_next_le_M : K_next ≤ M :=
        le_inf (iInf_le L prevIdx) (iInf_le L (Fin.last (m + 2)))
      have hM_le_last : M ≤ L (Fin.last (m + 2)) := inf_le_right
      have hM_le_prev : M ≤ L prevIdx := inf_le_left
      have hK_next_eq : K_next = K_prev ⊓ L (Fin.last (m + 2)) := by
        ext g
        simp only [K_next, K_prev, L', Subgroup.mem_iInf, Subgroup.mem_inf]
        refine ⟨fun hg ↦ ⟨fun j ↦ hg j.castSucc, hg (Fin.last (m + 2))⟩, fun ⟨h1, h2⟩ i ↦ ?_⟩
        exact Fin.lastCases h2 (fun j ↦ h1 j) i
      have hK_next_le_prev : K_next ≤ K_prev := by
        rw [hK_next_eq]
        exact inf_le_left
      obtain ⟨A₀, -, hA₀⟩ := exists_simple_fdRep_of_mem_irr hα₀
      obtain ⟨A_last, -, hA_last⟩ := exists_simple_fdRep_of_mem_irr hα_last
      have hinf_A : charInner
          (resFDRepHom (Subgroup.inclusion (iInf_le L 0 : K_next ≤ L 0)) A₀).character
          (resFDRepHom (Subgroup.inclusion
            (iInf_le L (Fin.last (m + 2)) : K_next ≤ L (Fin.last (m + 2))))
            A_last).character ≠ 0 := by
        have h1 : (resFDRepHom (Subgroup.inclusion (iInf_le L 0 : K_next ≤ L 0)) A₀).character =
            α₀ ∘ Subgroup.inclusion (iInf_le L 0 : K_next ≤ L 0) := by
          ext k; rw [character_resFDRepHom, Function.comp_apply, hA₀]; rfl
        have h2 : (resFDRepHom (Subgroup.inclusion
            (iInf_le L (Fin.last (m + 2)) : K_next ≤ L (Fin.last (m + 2)))) A_last).character =
            α_last ∘ Subgroup.inclusion
              (iInf_le L (Fin.last (m + 2)) : K_next ≤ L (Fin.last (m + 2))) := by
          ext k; rw [character_resFDRepHom, Function.comp_apply, hA_last]; rfl
        rw [h1, h2]
        exact hinf
      obtain ⟨γ, hγ_irr, hγ₀, hγ_last⟩ :=
        exists_common_constituent_of_charInner_fdRep_ne_zero
          (resFDRepHom (Subgroup.inclusion (iInf_le L 0 : K_next ≤ L 0)) A₀)
          (resFDRepHom (Subgroup.inclusion
            (iInf_le L (Fin.last (m + 2)) : K_next ≤ L (Fin.last (m + 2)))) A_last)
          hinf_A
      let V_M : FDRep ℂ ↥M := resFDRepHom (Subgroup.inclusion hM_le_last) A_last
      have hV_M_γ : charInner (V_M.character ∘ Subgroup.inclusion hK_next_le_M) γ ≠ 0 := by
        have heq : V_M.character ∘ Subgroup.inclusion hK_next_le_M =
            (resFDRepHom (Subgroup.inclusion
              (iInf_le L (Fin.last (m + 2)) : K_next ≤ L (Fin.last (m + 2))))
              A_last).character := by
          ext k
          rw [Function.comp_apply, character_resFDRepHom, character_resFDRepHom]
          rfl
        rw [heq]
        exact hγ_last
      obtain ⟨η, hη_irr, hη_VM, hηγ⟩ :=
        exists_intermediate_constituent hK_next_le_M V_M hV_M_γ
      obtain ⟨E, -, hE⟩ := exists_simple_fdRep_of_mem_irr hη_irr
      let M_sub : Subgroup ↥(L prevIdx) := M.subgroupOf (L prevIdx)
      let K_sub : Subgroup ↥(L prevIdx) := K_prev.subgroupOf (L prevIdx)
      let eM : ↥M_sub ≃* ↥M := Subgroup.subgroupOfEquivOfLe hM_le_prev
      let eK : ↥K_sub ≃* ↥K_prev :=
        Subgroup.subgroupOfEquivOfLe (iInf_le L' (Fin.last (m + 1)))
      let E_sub : FDRep ℂ ↥M_sub := resFDRepHom eM.toMonoidHom E
      let IndE_sub : FDRep ℂ ↥(L prevIdx) := TauCeti.indFDRep E_sub
      have hL0_eq : L' 0 = L 0 := congrArg L Fin.castSucc_zero
      have hK_prev_L0 : K_prev ≤ L 0 := hL0_eq ▸ iInf_le L' 0
      let A₀_Kprev : FDRep ℂ ↥K_prev :=
        resFDRepHom (Subgroup.inclusion hK_prev_L0) A₀
      let A₀_Ksub : FDRep ℂ ↥K_sub := resFDRepHom eK.toMonoidHom A₀_Kprev
      have hK_next_le_MK : K_next ≤ M ⊓ K_prev := le_inf hK_next_le_M hK_next_le_prev
      have hMK_le_Knext : M ⊓ K_prev ≤ K_next := by
        rw [hK_next_eq]
        exact le_inf inf_le_right (inf_le_left.trans hM_le_last)
      have hMK_eq : M ⊓ K_prev = K_next := le_antisymm hMK_le_Knext hK_next_le_MK
      have hMsub_inf_Ksub : charInner
          (E_sub.character ∘ Subgroup.inclusion (inf_le_left : M_sub ⊓ K_sub ≤ M_sub))
          (A₀_Ksub.character ∘ Subgroup.inclusion (inf_le_right : M_sub ⊓ K_sub ≤ K_sub)) ≠ 0 := by
        have hγ₀' : charInner
            (resFDRepHom (Subgroup.inclusion hK_next_le_prev) A₀_Kprev).character γ ≠ 0 := by
          have heq : (resFDRepHom (Subgroup.inclusion hK_next_le_prev) A₀_Kprev).character =
              (resFDRepHom (Subgroup.inclusion (iInf_le L 0 : K_next ≤ L 0)) A₀).character := by
            ext k
            dsimp only [A₀_Kprev]
            rw [character_resFDRepHom, Function.comp_apply,
              character_resFDRepHom, character_resFDRepHom]
            rfl
          rw [heq]
          exact hγ₀
        have hηγ' : charInner
            (resFDRepHom (Subgroup.inclusion hK_next_le_M) E).character γ ≠ 0 := by
          have heq : (resFDRepHom (Subgroup.inclusion hK_next_le_M) E).character =
              E.character ∘ Subgroup.inclusion hK_next_le_M := by
            ext k
            rw [character_resFDRepHom, Function.comp_apply]
          rw [heq, hE]
          exact hηγ
        have hcommon := charInner_fdRep_ne_zero_of_common_constituent
          (resFDRepHom (Subgroup.inclusion hK_next_le_M) E)
          (resFDRepHom (Subgroup.inclusion hK_next_le_prev) A₀_Kprev)
          hγ_irr hηγ' hγ₀'
        let φ_iso : ↥(M_sub ⊓ K_sub) ≃* ↥K_next :=
          { toFun := fun y ↦ ⟨(y.1 : ↥(L prevIdx)).1,
              hMK_eq ▸ ⟨y.2.1, y.2.2⟩⟩
            invFun := fun k ↦ ⟨⟨k.1, hM_le_prev (hK_next_le_M k.2)⟩,
              hK_next_le_M k.2, hK_next_le_prev k.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl
            map_mul' := fun _ _ ↦ rfl }
        let _ : Fintype ↥(M_sub ⊓ K_sub) := Fintype.ofFinite _
        let _ : Fintype ↥K_next := Fintype.ofFinite _
        rw [charInner_apply] at hcommon ⊢
        have hcard : Nat.card ↥(M_sub ⊓ K_sub) = Nat.card ↥K_next :=
          Nat.card_congr φ_iso.toEquiv
        rw [hcard]
        have hsum_eq :
            (∑ y : ↥(M_sub ⊓ K_sub),
              (E_sub.character ∘ Subgroup.inclusion (inf_le_left : M_sub ⊓ K_sub ≤ M_sub)) y *
                starRingEnd ℂ
                  ((A₀_Ksub.character ∘
                    Subgroup.inclusion (inf_le_right : M_sub ⊓ K_sub ≤ K_sub)) y)) =
            (∑ k : ↥K_next,
              (resFDRepHom (Subgroup.inclusion hK_next_le_M) E).character k *
                starRingEnd ℂ
                  ((resFDRepHom (Subgroup.inclusion hK_next_le_prev) A₀_Kprev).character k)) := by
          refine Fintype.sum_equiv φ_iso.toEquiv _ _ fun y ↦ ?_
          dsimp only [A₀_Kprev]
          rw [Function.comp_apply, character_resFDRepHom, Function.comp_apply,
            character_resFDRepHom, character_resFDRepHom, character_resFDRepHom,
            Function.comp_apply, character_resFDRepHom, Function.comp_apply,
            character_resFDRepHom, Function.comp_apply]
          congr 1
        rw [hsum_eq]
        exact hcommon
      have hMackey :=
        charInner_res_ind_ne_zero_of_charInner_inf_ne_zero E_sub A₀_Ksub hMsub_inf_Ksub
      have hMackey_Kprev : charInner
          (resFDRepHom (Subgroup.inclusion (iInf_le L' (Fin.last (m + 1)) :
            K_prev ≤ L' (Fin.last (m + 1)))) IndE_sub).character
          A₀_Kprev.character ≠ 0 := by
        let _ : Fintype ↥K_sub := Fintype.ofFinite _
        let _ : Fintype ↥K_prev := Fintype.ofFinite _
        rw [charInner_apply] at hMackey ⊢
        have hcard : Nat.card ↥K_prev = Nat.card ↥K_sub := Nat.card_congr eK.toEquiv.symm
        rw [hcard]
        have hsum_eq :
            (∑ k : ↥K_prev,
              (resFDRepHom (Subgroup.inclusion (iInf_le L' (Fin.last (m + 1)) :
                K_prev ≤ L' (Fin.last (m + 1)))) IndE_sub).character k *
                starRingEnd ℂ (A₀_Kprev.character k)) =
            (∑ x : ↥K_sub,
              (IndE_sub.character ∘ K_sub.subtype) x * starRingEnd ℂ (A₀_Ksub.character x)) := by
          refine (Fintype.sum_equiv eK.toEquiv _ _ fun x ↦ ?_).symm
          rw [Function.comp_apply, character_resFDRepHom, Function.comp_apply,
            character_resFDRepHom, Function.comp_apply, character_resFDRepHom,
            Function.comp_apply]
          congr 1
        rw [hsum_eq]
        exact hMackey
      obtain ⟨γ', hγ'_irr, hInd_γ', hγ'_A₀⟩ :=
        exists_mem_irr_of_charInner_fdRep_ne_zero _ _ hMackey_Kprev
      have hInd_γ'_comp : charInner
          (IndE_sub.character ∘ Subgroup.inclusion (iInf_le L' (Fin.last (m + 1)) :
            K_prev ≤ L' (Fin.last (m + 1)))) γ' ≠ 0 := by
        have heq : IndE_sub.character ∘ Subgroup.inclusion (iInf_le L' (Fin.last (m + 1)) :
            K_prev ≤ L' (Fin.last (m + 1))) =
            (resFDRepHom (Subgroup.inclusion (iInf_le L' (Fin.last (m + 1)) :
              K_prev ≤ L' (Fin.last (m + 1)))) IndE_sub).character := by
          ext k
          rw [Function.comp_apply, character_resFDRepHom]
          rfl
        rw [heq]
        exact hInd_γ'
      obtain ⟨α_prev, hα_prev_irr, hInd_prev, hprev_γ'⟩ :=
        exists_intermediate_constituent (iInf_le L' (Fin.last (m + 1)) :
          K_prev ≤ L' (Fin.last (m + 1))) IndE_sub hInd_γ'_comp
      obtain ⟨W_prev, -, hW_prev⟩ := exists_simple_fdRep_of_mem_irr hα_prev_irr
      let α₀' : ↥(L' 0) → ℂ := α₀ ∘ MulEquiv.subgroupCongr hL0_eq
      have hα₀' : α₀' ∈ TauCeti.irreducibleCharacters ℂ ↥(L' 0) :=
        comp_mem_irr_of_mulEquiv (MulEquiv.subgroupCongr hL0_eq) hα₀
      have hih_cond : charInner
          (α₀' ∘ Subgroup.inclusion (iInf_le L' 0 : K_prev ≤ L' 0))
          (α_prev ∘ Subgroup.inclusion
            (iInf_le L' (Fin.last (m + 1)) : K_prev ≤ L' (Fin.last (m + 1)))) ≠ 0 := by
        have h1 : α₀' ∘ Subgroup.inclusion (iInf_le L' 0 : K_prev ≤ L' 0) = A₀_Kprev.character := by
          ext k
          dsimp only [A₀_Kprev, α₀']
          rw [Function.comp_apply, Function.comp_apply, character_resFDRepHom,
            Function.comp_apply, hA₀]
          rfl
        have h2 : α_prev ∘ Subgroup.inclusion
            (iInf_le L' (Fin.last (m + 1)) : K_prev ≤ L' (Fin.last (m + 1))) =
            (resFDRepHom (Subgroup.inclusion
              (iInf_le L' (Fin.last (m + 1)) : K_prev ≤ L' (Fin.last (m + 1))))
              W_prev).character := by
          ext k
          rw [Function.comp_apply, character_resFDRepHom, Function.comp_apply, hW_prev]
        have hprev_γ'' : charInner
            (resFDRepHom (Subgroup.inclusion
              (iInf_le L' (Fin.last (m + 1)) : K_prev ≤ L' (Fin.last (m + 1)))) W_prev).character
            γ' ≠ 0 := by
          rwa [← h2]
        rw [h1, h2]
        exact charInner_fdRep_ne_zero_of_common_constituent _ _ hγ'_irr
          (charInner_ne_zero_symm.mp hγ'_A₀) hprev_γ''
      have hposet_eq0 :
          (⟨L 0, α₀, hL 0, hα₀⟩ : SubgroupCharPoset p e G) =
            ⟨L' 0, α₀', hL (0 : Fin (m + 2)).castSucc, hα₀'⟩ := by
        have hsub : ∀ {H₁ H₂ : Subgroup G} (hH : H₁ = H₂)
            {h₁ : H₁ ∈ subgroupsAbove p e G} {h₂ : H₂ ∈ subgroupsAbove p e G}
            {α₁ : ↥H₁ → ℂ} {α₂ : ↥H₂ → ℂ}
            {hα₁ : α₁ ∈ TauCeti.irreducibleCharacters ℂ ↥H₁}
            {hα₂ : α₂ ∈ TauCeti.irreducibleCharacters ℂ ↥H₂},
            α₁ = α₂ ∘ MulEquiv.subgroupCongr hH →
            (⟨H₁, α₁, h₁, hα₁⟩ : SubgroupCharPoset p e G) = ⟨H₂, α₂, h₂, hα₂⟩ := by
          intro H₁ H₂ hH h₁ h₂ α₁ α₂ hα₁ hα₂ hα
          subst hH
          subst hα
          rfl
        exact hsub hL0_eq.symm (funext fun _ ↦ rfl)
      have hconn₁ : ConnectedInPoset ⟨L 0, α₀, hL 0, hα₀⟩
          ⟨L prevIdx, α_prev, hL prevIdx, hα_prev_irr⟩ :=
        hposet_eq0 ▸ ih L' (fun j ↦ hL j.castSucc) hα₀' hα_prev_irr hih_cond
      have hInd_Wprev : charInner IndE_sub.character W_prev.character ≠ 0 := by
        rwa [hW_prev]
      rw [charInner_indFDRep_eq_res] at hInd_Wprev
      have hprev_η : charInner
          (α_prev ∘ Subgroup.inclusion hM_le_prev) η ≠ 0 := by
        rw [charInner_ne_zero_symm]
        let _ : Fintype ↥M_sub := Fintype.ofFinite _
        let _ : Fintype ↥M := Fintype.ofFinite _
        rw [charInner_apply] at hInd_Wprev ⊢
        have hcard : Nat.card ↥M = Nat.card ↥M_sub := Nat.card_congr eM.toEquiv.symm
        rw [hcard]
        have hsum_eq :
            (∑ y : ↥M, η y * starRingEnd ℂ ((α_prev ∘ Subgroup.inclusion hM_le_prev) y)) =
            (∑ x : ↥M_sub, E_sub.character x *
              starRingEnd ℂ ((W_prev.character ∘ M_sub.subtype) x)) := by
          refine (Fintype.sum_equiv eM.toEquiv _ _ fun x ↦ ?_).symm
          rw [character_resFDRepHom, Function.comp_apply, hE, Function.comp_apply, hW_prev]
          rfl
        rw [hsum_eq]
        exact hInd_Wprev
      have hpair_last : charInner
          (α_prev ∘ Subgroup.inclusion hM_le_prev)
          (α_last ∘ Subgroup.inclusion hM_le_last) ≠ 0 := by
        have h1 : α_prev ∘ Subgroup.inclusion hM_le_prev =
            (resFDRepHom (Subgroup.inclusion hM_le_prev) W_prev).character := by
          ext y
          rw [character_resFDRepHom, Function.comp_apply, hW_prev]
          rfl
        have h2 : α_last ∘ Subgroup.inclusion hM_le_last = V_M.character := by
          ext y
          rw [character_resFDRepHom, Function.comp_apply, hA_last]
          rfl
        have hprev_η' : charInner
            (resFDRepHom (Subgroup.inclusion hM_le_prev) W_prev).character η ≠ 0 := by
          rwa [← h1]
        rw [h1, h2]
        exact charInner_fdRep_ne_zero_of_common_constituent _ _ hη_irr hprev_η' hη_VM
      have hconn₂ : ConnectedInPoset
          ⟨L prevIdx, α_prev, hL prevIdx, hα_prev_irr⟩
          ⟨L (Fin.last (m + 2)), α_last, hL (Fin.last (m + 2)), hα_last⟩ :=
        connectedInPoset_of_charInner_inf_ne_zero hG
          (hL prevIdx) (hL (Fin.last (m + 2))) hα_prev_irr hα_last hpair_last
      exact hconn₁.trans hconn₂

end ChainConnectivity

end Papers.arxiv_2602_13354
