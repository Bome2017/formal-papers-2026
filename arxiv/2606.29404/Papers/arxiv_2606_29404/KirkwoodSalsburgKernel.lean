module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Philipp Neumann, "A Multi-Body
   Dobrushin-Sokal Criterion -- Part II", arXiv:2606.29404 (v1),
   https://arxiv.org/abs/2606.29404. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_29404.ConditionalBoltzmann

/-!
# Kirkwood-Salsburg Kernel and Conditional Spanning-Hypergraph Expansions

This module formalizes the Kirkwood-Salsburg convolutional hierarchy identity for
$\psi(\mathbf m + \mathbf n, \mathbf l \mid \mathbf b)$, its generalized `Fin 2` form, and the
conditional and unconditional spanning-hypergraph expansions of $\gamma(\delta_x, \mathbf x \mid
\mathbf y)$ and $\kappa(\delta_x \mid B)$ from `arXiv:2606.29404v1` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2606.29404».ksKernel_zero_middle`, `convBoltzmann_eq_sum_ksKernel`,
  `convBoltzmann_eq_genPoissonConv_ksKernel`: Kirkwood-Salsburg kernel identities.
* `Papers.«arxiv-2606.29404».ksKernel_diracConfig_tupleConfig_eq_sum_condSpanningHypergraphs`,
  `ksKernel_diracConfig_tupleConfig_eq_sum_spanningHypergraphs`,
  `ksKernel_diracConfig_finsetConfig_eq_sum_condSpanningHypergraphs`,
  `condBoltzmann_diracConfig_finsetConfig_eq_prod`: conditional spanning-hypergraph and product
  expansions.

## Source correspondence

* `arXiv:2606.29404v1`, Subsections 4.3--4.4 (`\label{eq:psi-gamma-psi}`,
  `\label{eq:gamma-kappa-span-sum}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2606_29404

/-! ### Kirkwood-Salsburg Kernel, Hierarchy, and Conditional Spanning Hypergraphs -/

private lemma toLeft_toRight_ext {α β : Type*} {S₁ S₂ : Finset (α ⊕ β)}
    (hL : S₁.toLeft = S₂.toLeft) (hR : S₁.toRight = S₂.toRight) : S₁ = S₂ := by
  rw [← Finset.toLeft_disjSum_toRight (u := S₁), ← Finset.toLeft_disjSum_toRight (u := S₂), hL, hR]

private lemma mem_finsetCongr_iff {α β : Type*} (e : α ≃ β) (s : Finset α) (b : β) :
    b ∈ Equiv.finsetCongr e s ↔ e.symm b ∈ s := by simp [Equiv.finsetCongr_apply]

private lemma apply_mem_finsetCongr_iff {α β : Type*} (e : α ≃ β) (s : Finset α) (a : α) :
    e a ∈ Equiv.finsetCongr e s ↔ a ∈ s := by
  rw [mem_finsetCongr_iff, Equiv.symm_apply_apply]

private lemma sum_prod_finsetCongr {A B : Type*} (e : A ≃ B)
    (sA : Finset (Finset (Finset A))) (sB : Finset (Finset (Finset B)))
    (wA : Finset A → ℂ) (wB : Finset B → ℂ)
    (hs : ∀ h, h ∈ sA ↔ Equiv.finsetCongr (Equiv.finsetCongr e) h ∈ sB)
    (hw : ∀ s, wA s = wB (Equiv.finsetCongr e s)) :
    ∑ h ∈ sA, ∏ s ∈ h, wA s = ∑ h ∈ sB, ∏ t ∈ h, wB t := by
  let liftE := Equiv.finsetCongr e; let liftH := Equiv.finsetCongr liftE
  refine Finset.sum_bij (fun h _ ↦ liftH h) (fun h hh ↦ (hs h).mp hh)
    (fun _ _ _ _ heq ↦ liftH.injective heq)
    (fun h' hh' ↦ ⟨liftH.symm h', (hs _).mpr (by rwa [Equiv.apply_symm_apply]),
      Equiv.apply_symm_apply _ _⟩) fun h _ ↦
    Finset.prod_bij (fun s _ ↦ liftE s) (fun s hs' ↦ (apply_mem_finsetCongr_iff liftE h s).mpr hs')
      (fun _ _ _ _ heq ↦ liftE.injective heq)
      (fun t ht ↦ ⟨liftE.symm t, (mem_finsetCongr_iff liftE h t).mp ht, Equiv.apply_symm_apply _ _⟩)
      fun s _ ↦ hw s

private lemma tupleSubConfig_finsetCongr {A B X : Type*} (e : A ≃ B)
    (xs : A → X) (ys : B → X) (hxy : ∀ a, ys (e a) = xs a) (s : Finset A) :
    tupleSubConfig ys (Equiv.finsetCongr e s) = tupleSubConfig xs s := by
  rw [Equiv.finsetCongr_apply, tupleSubConfig_def, tupleSubConfig_def, Finset.sum_map]
  exact Finset.sum_congr rfl fun a _ ↦ by simp [hxy a]

private lemma tupleConfig_sumElim {J K X : Type*} [Fintype J] [Fintype K]
    (xs : J → X) (ys : K → X) :
    tupleConfig (Sum.elim xs ys) = tupleConfig xs + tupleConfig ys := by
  rw [tupleConfig_def, tupleConfig_def, tupleConfig_def, Fintype.sum_sum_type]; rfl

/-- Evaluating the Kirkwood-Salsburg kernel at $\mathbf n = 0$ recovers
$\kappa(\mathbf m \mid \mathbf b)$. -/
@[simp]
theorem ksKernel_zero_middle {X : Type*} (V : Potential X) (m b : X →₀ ℕ) :
    ksKernel V m 0 b = condBoltzmann V m b := by
  rw [ksKernel_apply, poissonConv_apply_zero, zero_add, alternatingSign_apply, configCard_zero,
    pow_zero, mul_one]

/-- Kirkwood-Salsburg convolutional identity for $\psi(\mathbf m + \mathbf n, \mathbf l \mid
\mathbf b)$. -/
theorem convBoltzmann_eq_sum_ksKernel {X : Type*} (V : Potential X) (m n l b : X →₀ ℕ) :
    convBoltzmann V (m + n) l b =
      ∑ kk' ∈ poissonAntidiag l,
        (multiChoose l kk'.1 : ℂ) * ksKernel V m kk'.1 (n + b) *
          convBoltzmann V (n + kk'.1) kk'.2 b := by
  classical
  have hmc : ∀ {a c d : X →₀ ℕ}, a + (c + d) = l →
      multiChoose l a * multiChoose (c + d) c = multiChoose l c * multiChoose (a + d) a :=
    fun {a c d} hsum ↦ Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.mul_pos
        (configFactorial_pos a) (configFactorial_pos c)) (configFactorial_pos d)) <| by
      have h1 : multiChoose l a * (configFactorial a * (multiChoose (c + d) c *
          (configFactorial c * configFactorial d))) = configFactorial l := by
        rw [multiChoose_mul_factorial_of_add rfl, multiChoose_mul_factorial_of_add hsum]
      have h2 : multiChoose l c * (configFactorial c * (multiChoose (a + d) a *
          (configFactorial a * configFactorial d))) = configFactorial l := by
        rw [multiChoose_mul_factorial_of_add rfl,
          multiChoose_mul_factorial_of_add (by rw [← hsum]; abel)]
      linarith [h1, h2]
  have hks1 : poissonConv (fun k ↦ ksKernel V m k (n + b)) (fun _ ↦ 1) =
      fun k ↦ condBoltzmann V m (k + (n + b)) := by
    rw [show (fun k ↦ ksKernel V m k (n + b)) =
          poissonConv (fun k ↦ condBoltzmann V m (k + (n + b))) alternatingSign from
        funext fun k ↦ ksKernel_apply V m k (n + b),
      poissonConv_assoc, poissonConv_alternatingSign_const_one, poissonConv_convOne]
  have hlhs : convBoltzmann V (m + n) l b =
      ∑ p ∈ (poissonAntidiag l).sigma (fun ab ↦ poissonAntidiag ab.2),
        ((multiChoose l p.1.1 * multiChoose p.1.2 p.2.1 : ℕ) : ℂ) *
          convInv (fun r ↦ condBoltzmann V r b) p.1.1 * ksKernel V m p.2.1 (n + b) *
          condBoltzmann V (n + p.2.1 + p.2.2) b := by
    rw [convBoltzmann_apply, poissonConv_apply, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun ab _ ↦ ?_
    rw [shiftDeriv_apply, add_assoc, condBoltzmann_add_left,
      show n + ab.2 + b = ab.2 + (n + b) by rw [add_assoc, add_left_comm],
      ← congrFun hks1 ab.2, poissonConv_apply, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun cd hcd ↦ by
      rw [← mem_poissonAntidiag.mp hcd, ← add_assoc n cd.1 cd.2, Nat.cast_mul]; ring
  have hrhs : ∑ kk' ∈ poissonAntidiag l, (multiChoose l kk'.1 : ℂ) *
        ksKernel V m kk'.1 (n + b) * convBoltzmann V (n + kk'.1) kk'.2 b =
      ∑ q ∈ (poissonAntidiag l).sigma (fun kk' ↦ poissonAntidiag kk'.2),
        ((multiChoose l q.1.1 * multiChoose q.1.2 q.2.1 : ℕ) : ℂ) *
          convInv (fun r ↦ condBoltzmann V r b) q.2.1 * ksKernel V m q.1.1 (n + b) *
          condBoltzmann V (n + q.1.1 + q.2.2) b := by
    rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun kk' _ ↦ ?_
    rw [convBoltzmann_apply, poissonConv_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [shiftDeriv_apply, Nat.cast_mul]; ring
  rw [hlhs, hrhs]
  exact Finset.sum_bij (fun p _ ↦ ⟨(p.2.1, p.1.1 + p.2.2), (p.1.1, p.2.2)⟩)
    (fun ⟨⟨a, r⟩, ⟨c, d⟩⟩ hp ↦ let ⟨h1, h2⟩ := Finset.mem_sigma.mp hp
      Finset.mem_sigma.mpr ⟨mem_poissonAntidiag.mpr (by
        rw [← mem_poissonAntidiag.mp h1, ← mem_poissonAntidiag.mp h2, add_left_comm]),
        mem_poissonAntidiag.mpr rfl⟩)
    (fun ⟨⟨a₁, r₁⟩, ⟨c₁, d₁⟩⟩ hp₁ ⟨⟨a₂, r₂⟩, ⟨c₂, d₂⟩⟩ hp₂ heq ↦ by
      have hc₁ := mem_poissonAntidiag.mp (Finset.mem_sigma.mp hp₁).2
      have hc₂ := mem_poissonAntidiag.mp (Finset.mem_sigma.mp hp₂).2
      simp only [Sigma.mk.injEq, Prod.mk.injEq, heq_eq_eq] at heq
      rcases heq with ⟨⟨rfl, _⟩, ⟨rfl, rfl⟩⟩; dsimp only at hc₁ hc₂; rw [← hc₁, ← hc₂])
    (fun ⟨⟨c, s⟩, ⟨a, d⟩⟩ hq ↦ let ⟨h1, h2⟩ := Finset.mem_sigma.mp hq
      have had : a + d = s := mem_poissonAntidiag.mp h2
      ⟨⟨(a, c + d), (c, d)⟩, Finset.mem_sigma.mpr ⟨mem_poissonAntidiag.mpr
        (by rw [← mem_poissonAntidiag.mp h1, ← had, add_left_comm]),
        mem_poissonAntidiag.mpr rfl⟩, by simp [had]⟩)
    fun ⟨⟨a, r⟩, ⟨c, d⟩⟩ hp ↦ by
      have hc : c + d = r := mem_poissonAntidiag.mp (Finset.mem_sigma.mp hp).2
      dsimp only; rw [← hc, hmc (hc ▸ mem_poissonAntidiag.mp (Finset.mem_sigma.mp hp).1)]

private def fin2PairEquiv (α : Type*) : α × α ≃ (Fin 2 → α) where
  toFun p i := if i = 0 then p.1 else p.2
  invFun ks := (ks 0, ks 1)
  left_inv := fun ⟨_, _⟩ ↦ rfl
  right_inv ks := by funext i; fin_cases i <;> rfl

/-- Generalized binary convolution form of the Kirkwood-Salsburg identity over `Fin 2`. -/
theorem convBoltzmann_eq_genPoissonConv_ksKernel {X : Type*} (V : Potential X) (m n l b : X →₀ ℕ) :
    convBoltzmann V (m + n) l b =
      genPoissonConv (fun ks : Fin 2 → (X →₀ ℕ) ↦
        ksKernel V m (ks 0) (n + b) * convBoltzmann V (n + ks 0) (ks 1) b) l := by
  let e := fin2PairEquiv (X →₀ ℕ)
  rw [convBoltzmann_eq_sum_ksKernel, genPoissonConv_apply]
  exact Finset.sum_bij (fun kk' _ ↦ e kk')
    (fun _ hkk' ↦ by
      rw [mem_poissonFinAntidiag, Fin.sum_univ_two]; exact mem_poissonAntidiag.mp hkk')
    (fun _ _ _ _ heq ↦ e.injective heq)
    (fun ks hks ↦ ⟨(ks 0, ks 1), mem_poissonAntidiag.mpr (by
      have h := mem_poissonFinAntidiag.mp hks; rwa [Fin.sum_univ_two] at h), e.right_inv ks⟩)
    fun kk' hkk' ↦ by
      have hmult : multiChoose l kk'.1 = multiMultinomial l (e kk') := by
        refine Nat.eq_of_mul_eq_mul_right
          (Nat.mul_pos (configFactorial_pos kk'.1) (configFactorial_pos kk'.2)) ?_
        rw [multiChoose_mul_factorial_of_add (mem_poissonAntidiag.mp hkk')]
        have hm := multiMultinomial_mul_prod_factorial (show ∑ i : Fin 2, e kk' i = l by
          rw [Fin.sum_univ_two]; exact mem_poissonAntidiag.mp hkk')
        rw [Fin.prod_univ_two] at hm; exact hm.symm
      rw [hmult, mul_assoc]; rfl

private lemma boolean_mobius_inversion {J : Type*} [Fintype J] [DecidableEq J]
    (G : Finset J → ℂ) :
    ∑ K ∈ (Finset.univ : Finset J).powerset,
        (∑ S ∈ K.powerset, G S) * (-1 : ℂ) ^ (Finset.univ \ K).card =
      G Finset.univ := by
  have hswap : ∑ K ∈ (Finset.univ : Finset J).powerset,
        (∑ S ∈ K.powerset, G S) * (-1 : ℂ) ^ (Finset.univ \ K).card =
      ∑ S ∈ (Finset.univ : Finset J).powerset, G S *
        ∑ K ∈ (Finset.univ : Finset J).powerset.filter (fun K ↦ S ⊆ K),
          (-1 : ℂ) ^ (Finset.univ \ K).card := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_congr rfl fun K _ ↦
        (show ∑ S ∈ K.powerset, G S * (-1 : ℂ) ^ (Finset.univ \ K).card =
            ∑ S ∈ (Finset.univ : Finset J).powerset,
              if S ⊆ K then G S * (-1 : ℂ) ^ (Finset.univ \ K).card else 0 by
          rw [← Finset.sum_filter]; congr 1; ext S; simp), Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.sum_filter, Finset.mul_sum]
  rw [hswap, Finset.sum_eq_single (Finset.univ : Finset J)]
  · rw [show (Finset.univ : Finset J).powerset.filter (fun K ↦ Finset.univ ⊆ K) = {Finset.univ} by
        ext K; simp [Finset.univ_subset_iff],
      Finset.sum_singleton, Finset.sdiff_self, Finset.card_empty, pow_zero, mul_one]
  · intro S _ hne
    have hsub : ∑ K ∈ (Finset.univ : Finset J).powerset.filter (fun K ↦ S ⊆ K),
          (-1 : ℂ) ^ (Finset.univ \ K).card =
        ∑ T ∈ (Finset.univ \ S).powerset, (-1 : ℂ) ^ T.card :=
      Finset.sum_bij (fun K _ ↦ Finset.univ \ K)
        (fun _ hK ↦ Finset.mem_powerset.mpr fun _ hx ↦ Finset.mem_sdiff.mpr
          ⟨(Finset.mem_sdiff.mp hx).1,
            fun hxS ↦ (Finset.mem_sdiff.mp hx).2 ((Finset.mem_filter.mp hK).2 hxS)⟩)
        (fun _ _ _ _ heq ↦ Finset.ext fun x ↦ by
          have hx := Finset.ext_iff.mp heq x
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hx; tauto)
        (fun T hT ↦ ⟨Finset.univ \ T, Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), fun x hxS ↦ Finset.mem_sdiff.mpr
            ⟨Finset.mem_univ x, fun hxT ↦
              (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hT hxT)).2 hxS⟩⟩, by ext x; simp⟩)
        fun _ _ ↦ rfl
    have hbin : ∑ T ∈ (Finset.univ \ S).powerset, ∏ _x ∈ T, (-1 : ℂ) =
        ∏ _x ∈ (Finset.univ \ S), (1 + (-1 : ℂ)) := (Finset.prod_one_add _).symm
    simp only [Finset.prod_const, add_neg_cancel] at hbin
    rw [hsub, hbin, zero_pow (Finset.card_pos.mpr (by
      rwa [Finset.nonempty_iff_ne_empty, ne_eq, Finset.sdiff_eq_empty_iff_subset,
        Finset.univ_subset_iff])).ne', mul_zero]
  · exact fun h ↦ absurd (Finset.mem_powerset.mpr (Finset.subset_univ _)) h

private lemma sum_condSpanningHypergraphs_congr_equiv {A B K : Type*} [Fintype A] [Fintype B]
    [Fintype K] (e : A ≃ B) (wA : Finset (A ⊕ K) → ℂ) (wB : Finset (B ⊕ K) → ℂ)
    (hw : ∀ s : Finset (A ⊕ K), wA s = wB (s.map (e.sumCongr (Equiv.refl K)).toEmbedding)) :
    ∑ h ∈ condSpanningHypergraphs A K, ∏ s ∈ h, wA s =
      ∑ h ∈ condSpanningHypergraphs B K, ∏ t ∈ h, wB t := by
  classical
  let eK := e.sumCongr (Equiv.refl K)
  let liftE := Equiv.finsetCongr eK; let liftH := Equiv.finsetCongr liftE
  refine sum_prod_finsetCongr eK _ _ _ _ (fun h ↦ ?_) fun s ↦ by
    rw [Equiv.finsetCongr_apply]; exact hw s
  rw [mem_condSpanningHypergraphs, mem_condSpanningHypergraphs]
  refine ⟨fun ⟨hne, hcov⟩ ↦ ⟨fun t ht ↦ ?_, fun b ↦ ?_⟩,
    fun ⟨hne, hcov⟩ ↦ ⟨fun s hs ↦ ?_, fun a ↦ ?_⟩⟩
  · rcases hne (liftE.symm t) ((mem_finsetCongr_iff liftE h t).mp ht) with ⟨a, ha⟩
    exact ⟨e a, by rw [← Equiv.apply_symm_apply liftE t]
                   exact (apply_mem_finsetCongr_iff eK _ (Sum.inl a)).mpr ha⟩
  · rcases hcov (e.symm b) with ⟨s, hs, hb⟩
    exact ⟨liftE s, (apply_mem_finsetCongr_iff liftE h s).mpr hs,
      (mem_finsetCongr_iff eK s (Sum.inl b)).mpr (by simpa [eK] using hb)⟩
  · rcases hne (liftE s) ((apply_mem_finsetCongr_iff liftE h s).mpr hs) with ⟨b, hb⟩
    exact ⟨e.symm b, by simpa [eK] using (mem_finsetCongr_iff eK s (Sum.inl b)).mp hb⟩
  · rcases hcov (e a) with ⟨t, ht, ha⟩
    exact ⟨liftE.symm t, (mem_finsetCongr_iff liftE h t).mp ht,
      (apply_mem_finsetCongr_iff eK _ (Sum.inl a)).mp (by rwa [Equiv.apply_symm_apply])⟩

private lemma map_subtype_powerset_surj {J : Type*} {B e : Finset J} (he : e ⊆ B) :
    ∃ S : Finset B, S.map ⟨Subtype.val, Subtype.val_injective⟩ = e := by
  classical
  refine ⟨Finset.univ.filter fun u : B ↦ u.1 ∈ e, Finset.ext fun y ↦ ?_⟩
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk, Subtype.exists]
  exact ⟨fun ⟨_, _, hae, hya⟩ ↦ hya ▸ hae, fun hye ↦ ⟨y, he hye, hye, rfl⟩⟩

private noncomputable def subtypeMapEquiv {J : Type*} {K : Finset J} (S : Finset K) :
    S ≃ (S.map ⟨Subtype.val, Subtype.val_injective⟩ : Finset J) :=
  Equiv.ofBijective (fun u ↦ ⟨u.1.1, Finset.mem_map.mpr ⟨u.1, u.2, rfl⟩⟩)
    ⟨fun _ _ h ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj h)),
      fun v ↦ let ⟨u, hu, heq⟩ := Finset.mem_map.mp v.2; ⟨⟨u, hu⟩, Subtype.ext heq⟩⟩

/-- Conditional spanning-hypergraph expansion of $\gamma(\delta_x, \mathbf x \mid \mathbf y)$. -/
theorem ksKernel_diracConfig_tupleConfig_eq_sum_condSpanningHypergraphs {J K X : Type*}
    [Fintype J] [Fintype K] (V : Potential X) (x : X) (xs : J → X) (ys : K → X) :
    ksKernel V (diracConfig x) (tupleConfig xs) (tupleConfig ys) =
      condBoltzmann V (diracConfig x) (tupleConfig ys) *
        ∑ h ∈ condSpanningHypergraphs J K,
          ∏ e ∈ h, mayerFun V (diracConfig x + tupleSubConfig (Sum.elim xs ys) e) := by
  classical
  let G : Finset J → ℂ := fun S ↦
    ∑ hS ∈ condSpanningHypergraphs S K,
      ∏ e ∈ hS, mayerFun V (diracConfig x + tupleSubConfig (Sum.elim xs ys)
        (e.map ⟨Sum.map Subtype.val id, Subtype.val_injective.sumMap Function.injective_id⟩))
  have hK : ∀ L : Finset J,
      condBoltzmann V (diracConfig x) (tupleSubConfig xs L + tupleConfig ys) =
        condBoltzmann V (diracConfig x) (tupleConfig ys) * ∑ S ∈ L.powerset, G S := fun L ↦ by
    rw [condBoltzmann_diracConfig, condBoltzmann_diracConfig,
      show tupleSubConfig xs L = tupleConfig (fun j : L ↦ xs j.1) by
        rw [tupleSubConfig_def, tupleConfig_def, ← Finset.sum_coe_sort L],
      ← tupleConfig_sumElim, condPotential_tupleConfig, condPotential_tupleConfig]
    let allS := (Finset.univ : Finset (L ⊕ K)).powerset
    rw [← Finset.sum_filter_add_sum_filter_not allS (fun e ↦ ∃ u : L, Sum.inl u ∈ e), expNeg_add,
      mul_comm]
    have hR : ∑ e ∈ allS.filter (fun e ↦ ¬ ∃ u : L, Sum.inl u ∈ e),
          V (diracConfig x + tupleSubConfig (Sum.elim (fun j : L ↦ xs j.1) ys) e) =
        ∑ T ∈ (Finset.univ : Finset K).powerset, V (diracConfig x + tupleSubConfig ys T) := by
      have hLemp : ∀ {e : Finset (L ⊕ K)}, (¬ ∃ u : L, Sum.inl u ∈ e) → e.toLeft = ∅ := fun h ↦ by
        ext u; simp only [Finset.mem_toLeft, Finset.notMem_empty, iff_false]
        exact fun hu ↦ h ⟨u, hu⟩
      exact Finset.sum_bij (fun e _ ↦ e.toRight)
        (fun _ _ ↦ Finset.mem_powerset.mpr (Finset.subset_univ _))
        (fun _ he₁ _ he₂ heq ↦ toLeft_toRight_ext
          ((hLemp (Finset.mem_filter.mp he₁).2).trans (hLemp (Finset.mem_filter.mp he₂).2).symm)
          heq)
        (fun T _ ↦ ⟨(∅ : Finset L).disjSum T, Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), fun ⟨u, hu⟩ ↦ by
            simpa using Finset.mem_disjSum.mp hu⟩, Finset.toRight_disjSum⟩)
        fun e he ↦ by
          rw [tupleSubConfig_sumElim, hLemp (Finset.mem_filter.mp he).2,
            tupleSubConfig_empty, zero_add]
    rw [hR]; congr 1
    rw [expNeg_sum, Finset.prod_congr rfl (fun _ _ ↦ (one_add_mayerFun V _).symm),
      Finset.prod_one_add,
      show (allS.filter (fun e ↦ ∃ u : L, Sum.inl u ∈ e)).powerset = condHypergraphs L K by
        ext h; simp [allS, mem_condHypergraphs, Finset.subset_iff],
      sum_condHypergraphs_prod_eq_sum_condSpanningHypergraphs]
    exact Finset.sum_bij (fun S _ ↦ S.map ⟨Subtype.val, Subtype.val_injective⟩)
      (fun _ _ ↦ Finset.mem_powerset.mpr fun _ hj ↦
        let ⟨u, _, hu⟩ := Finset.mem_map.mp hj; hu ▸ u.2)
      (fun _ _ _ _ heq ↦ Finset.map_injective _ heq)
      (fun _ hS ↦ let ⟨T, hT⟩ := map_subtype_powerset_surj (Finset.mem_powerset.mp hS)
        ⟨T, Finset.mem_powerset.mpr (Finset.subset_univ _), hT⟩)
      fun S _ ↦ sum_condSpanningHypergraphs_congr_equiv (subtypeMapEquiv S) _ _ fun e ↦ by
        congr 2; rw [tupleSubConfig_def, tupleSubConfig_def, Finset.sum_map, Finset.sum_map,
          Finset.sum_map]; exact Finset.sum_congr rfl fun z _ ↦ by cases z <;> rfl
  have hcard : ∀ S : Finset J, configCard (tupleSubConfig xs S) = S.card := fun S ↦ by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [tupleSubConfig_def, Finset.sum_insert ha, ← tupleSubConfig_def, configCard_add,
        configCard_diracConfig, ih, Finset.card_insert_of_notMem ha, Nat.add_comm]
  rw [ksKernel_apply, poissonConv_tupleConfig,
    show ∑ L ∈ (Finset.univ : Finset J).powerset,
          condBoltzmann V (diracConfig x) (tupleSubConfig xs L + tupleConfig ys) *
            alternatingSign (tupleSubConfig xs
              (@SDiff.sdiff (Finset J) (@Finset.instSDiff J (Classical.decEq J)) Finset.univ L)) =
        condBoltzmann V (diracConfig x) (tupleConfig ys) *
          ∑ L ∈ (Finset.univ : Finset J).powerset,
            (∑ S ∈ L.powerset, G S) * (-1 : ℂ) ^ (Finset.univ \ L).card by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun L _ ↦ ?_
      rw [show @SDiff.sdiff (Finset J) (@Finset.instSDiff J (Classical.decEq J)) Finset.univ L =
          Finset.univ \ L by ext j; simp,
        hK L, alternatingSign_apply, hcard, mul_assoc],
    boolean_mobius_inversion G]
  congr 1
  exact sum_condSpanningHypergraphs_congr_equiv (Equiv.subtypeUnivEquiv Finset.mem_univ) _ _
    fun _ ↦ by congr 2

/-- Spanning-hypergraph expansion of $\gamma(\delta_x, \mathbf x \mid \mathbf b)$. -/
theorem ksKernel_diracConfig_tupleConfig_eq_sum_spanningHypergraphs {J X : Type*} [Fintype J]
    (V : Potential X) (x : X) (xs : J → X) (b : X →₀ ℕ) :
    ksKernel V (diracConfig x) (tupleConfig xs) b =
      condBoltzmann V (diracConfig x) b *
        ∑ h ∈ spanningHypergraphs J,
          ∏ e ∈ h, condMayerFun V (diracConfig x + tupleSubConfig xs e) b := by
  classical
  let Vb : Potential X := fun r ↦ condPotential V r b
  have hcb : ∀ m n, condBoltzmann Vb m n = condBoltzmann V m (n + b) := fun m n ↦ by
    rw [condBoltzmann_apply, condBoltzmann_apply]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by
      congr 1; rw [condPotential_apply Vb, condPotential_add_right V]
  have hmain := ksKernel_diracConfig_tupleConfig_eq_sum_condSpanningHypergraphs Vb x xs Empty.elim
  rw [show tupleConfig (Empty.elim : Empty → X) = 0 by rw [tupleConfig_def]; simp,
    show ksKernel Vb (diracConfig x) (tupleConfig xs) 0 =
        ksKernel V (diracConfig x) (tupleConfig xs) b by
      rw [ksKernel_apply, ksKernel_apply]; congr 1; ext k; rw [add_zero, hcb],
    hcb, zero_add] at hmain
  rw [hmain]; congr 1
  let eJ := Equiv.sumEmpty J Empty
  let liftE := Equiv.finsetCongr eJ; let liftH := Equiv.finsetCongr liftE
  refine sum_prod_finsetCongr eJ _ _ _ _ (fun h ↦ ?_) fun s ↦ by
    rw [mayerFun_apply, condMayerFun_apply]; congr 4
    exact (tupleSubConfig_finsetCongr eJ (Sum.elim xs Empty.elim) xs
      (fun z ↦ by cases z with | inl j => rfl | inr p => exact p.elim) s).symm
  rw [mem_condSpanningHypergraphs, mem_spanningHypergraphs]
  refine ⟨fun ⟨hne, hcov⟩ ↦ ⟨fun t ht ↦ ?_, fun j ↦ ?_⟩,
    fun ⟨hne, hcov⟩ ↦ ⟨fun s hs ↦ ?_, fun j ↦ ?_⟩⟩
  · rcases hne (liftE.symm t) ((mem_finsetCongr_iff liftE h t).mp ht) with ⟨j, hj⟩
    exact ⟨j, by rw [← Equiv.apply_symm_apply liftE t]
                 exact (apply_mem_finsetCongr_iff eJ _ (Sum.inl j)).mpr hj⟩
  · rcases hcov j with ⟨s, hs, hj⟩
    exact ⟨liftE s, (apply_mem_finsetCongr_iff liftE h s).mpr hs,
      (apply_mem_finsetCongr_iff eJ s (Sum.inl j)).mpr hj⟩
  · rcases hne (liftE s) ((apply_mem_finsetCongr_iff liftE h s).mpr hs) with ⟨j, hj⟩
    exact ⟨j, (apply_mem_finsetCongr_iff eJ s (Sum.inl j)).mp hj⟩
  · rcases hcov j with ⟨t, ht, hj⟩
    exact ⟨liftE.symm t, (mem_finsetCongr_iff liftE h t).mp ht,
      (apply_mem_finsetCongr_iff eJ _ (Sum.inl j)).mp (by rwa [Equiv.apply_symm_apply])⟩

/-- Finite-subset conditional spanning-hypergraph expansion of $\gamma(\delta_x, Y \mid B)$. -/
theorem ksKernel_diracConfig_finsetConfig_eq_sum_condSpanningHypergraphs {X : Type*}
    (V : Potential X) (x : X) {Y B : Finset X} (hdisj : Disjoint Y B) :
    ksKernel V (diracConfig x) (finsetConfig Y) (finsetConfig B) =
      condBoltzmann V (diracConfig x) (finsetConfig B) *
        ∑ h ∈ condSpanningHypergraphs Y B,
          ∏ e ∈ h, mayerFun V (diracConfig x +
            finsetConfig (@Finset.image (Y ⊕ B) X (Classical.decEq X)
              (Sum.elim Subtype.val Subtype.val) e)) := by
  classical
  have hinj : Function.Injective (Sum.elim (Subtype.val : Y → X) (Subtype.val : B → X)) := by
    rintro (y₁ | b₁) (y₂ | b₂) heq <;> simp only [Sum.elim_inl, Sum.elim_inr] at heq
    · exact congrArg Sum.inl (Subtype.ext heq)
    · exact (Finset.disjoint_left.mp hdisj y₁.2 (heq ▸ b₂.2)).elim
    · exact (Finset.disjoint_left.mp hdisj y₂.2 (heq.symm ▸ b₁.2)).elim
    · exact congrArg Sum.inr (Subtype.ext heq)
  rw [← tupleConfig_subtype_val Y, ← tupleConfig_subtype_val B,
    ksKernel_diracConfig_tupleConfig_eq_sum_condSpanningHypergraphs]
  congr 1; refine Finset.sum_congr rfl fun _ _ ↦ Finset.prod_congr rfl fun e _ ↦ ?_
  congr 2
  rw [show @Finset.image (Y ⊕ B) X (Classical.decEq X) (Sum.elim Subtype.val Subtype.val) e =
      e.image (Sum.elim (Subtype.val : Y → X) (Subtype.val : B → X)) by ext z; simp,
    tupleSubConfig_def, finsetConfig_def, Finset.sum_image (fun _ _ _ _ hab ↦ hinj hab)]

/-- Product formula $\kappa(\delta_x \mid B) = \prod_{e \subseteq B} e^{-V(\delta_x + e)}$. -/
theorem condBoltzmann_diracConfig_finsetConfig_eq_prod {X : Type*} (V : Potential X) (x : X)
    (B : Finset X) :
    condBoltzmann V (diracConfig x) (finsetConfig B) =
      ∏ e ∈ B.powerset, expNeg (V (diracConfig x + finsetConfig e)) := by
  classical
  rw [condBoltzmann_diracConfig, ← tupleConfig_subtype_val B, condPotential_tupleConfig, expNeg_sum]
  exact Finset.prod_bij (fun S _ ↦ S.map ⟨Subtype.val, Subtype.val_injective⟩)
    (fun _ _ ↦ Finset.mem_powerset.mpr fun _ hy ↦ let ⟨u, _, hu⟩ := Finset.mem_map.mp hy; hu ▸ u.2)
    (fun _ _ _ _ heq ↦ Finset.map_injective _ heq)
    (fun _ he ↦ let ⟨S, hS⟩ := map_subtype_powerset_surj (Finset.mem_powerset.mp he)
      ⟨S, Finset.mem_powerset.mpr (Finset.subset_univ _), hS⟩)
    fun _ _ ↦ by rw [tupleSubConfig_subtype_val]

end Papers.arxiv_2606_29404
