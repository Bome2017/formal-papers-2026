module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhengmao He, "The product of two Scott
   sober complete lattices is not always Scott sober", arXiv:2609.39246,
   https://arxiv.org/abs/2609.39246. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_39246.Construction
public import Papers.arxiv_2609_39246.ScottSobrietyTransfer
public import Papers.arxiv_2609_39246.CountableIdealProduct
public import Papers.arxiv_2609_39246.CoreTreeSetup
public import Papers.arxiv_2609_39246.GammaSupportReduction
public import Papers.arxiv_2609_39246.CoreTreeSobriety
public import Papers.arxiv_2609_39246.FactorP2Claims
public import Papers.arxiv_2609_39246.FactorP2Sobriety
public import Papers.arxiv_2609_39246.FactorP1Decomposition
public import Papers.arxiv_2609_39246.FactorP1CoreEmbedding
public import Papers.arxiv_2609_39246.DiagonalIrreducibleProduct
public import Papers.arxiv_2609_39246.FactorP1Sobriety

/-!
# Formalization Umbrella for `arXiv:2609.39246`

Complete Lean 4 formalization of Zhengmao He, *"The product of two Scott sober complete lattices
is not always Scott sober"*, `arXiv:2609.39246` (2026), proving under standard Lean axioms that
the Scott closed set lattices $\Gamma P_1$ and $\Gamma P_2$ of the Miao–Xi–Jia–Li–Zhao dcpos
$P_1$ and $P_2$ are Scott sober co-frames whose binary order product
$\Gamma P_1 \times \Gamma P_2$ fails to be Scott sober.

## Modules

- `Papers.arxiv_2609_39246.Construction`: Miao–Xi–Jia–Li–Zhao dcpos $P_1$ and $P_2$, base
  poset $B$, directed completeness, and maximal element characterization.
- `Papers.arxiv_2609_39246.ScottSobrietyTransfer`: Lemmas 4.1–4.3 on Scott-open subspaces,
  non-principal directed suprema $N(U)$, and locally closed sobriety transfer for $\Sigma\Gamma$.
- `Papers.arxiv_2609_39246.CountableIdealProduct`: Lemmas 4.4–4.6 on products of posets with
  countably many non-principal ideals, coincidence of Scott and upper topologies on $\Gamma P$,
  and sobriety of $\Sigma\Gamma P$.
- `Papers.arxiv_2609_39246.CoreTreeSetup`: reference tree subdcpo $C_0 \subseteq P_1$ and
  Lemma 4.7 on non-principal directed suprema above $P_{r_s}$.
- `Papers.arxiv_2609_39246.GammaSupportReduction`: union-support reduction and open/closed
  retractions on $\Gamma P$ for Lemma 4.8.
- `Papers.arxiv_2609_39246.CoreTreeSobriety`: Lemma 4.8 proving that $\Sigma\Gamma C_0$ is
  sober.
- `Papers.arxiv_2609_39246.FactorP2Claims`: level-truncation reduction (Claims 1–4 and 6–8)
  for sobriety of $\Sigma\Gamma P_2$.
- `Papers.arxiv_2609_39246.FactorP2Sobriety`: Lemma 4.10 and conditional reduction of
  Theorem 4.11 ($\Sigma\Gamma P_2$ sober) to sobriety of $\Sigma\Gamma P_1$.
- `Papers.arxiv_2609_39246.FactorP1Decomposition`: Subclaims 4.1–4.3 on level-open pieces
  $O_k$ and density of $Y = \bigcup_{k=0}^{n_0} O_k$ in $\Sigma S$.
- `Papers.arxiv_2609_39246.FactorP1CoreEmbedding`: Subclaim 4.4 embedding $Y$ order-isomorphically
  as a locally closed subset $F^\sharp \cap U^\sharp \subseteq C_0$.
- `Papers.arxiv_2609_39246.DiagonalIrreducibleProduct`: Lemma 4.12 on irreducibility of
  $\Phi = \downarrow_{P_1 \times P_2}\{(a,a) \mid a \in \mathrm{Max}(B)\}$ and Theorem 4.13
  proving that $\Sigma(\Gamma P_1 \times \Gamma P_2)$ is not sober.
- `Papers.arxiv_2609_39246.FactorP1Sobriety`: Subclaim 4.5, Theorem 4.9 ($\Sigma\Gamma P_1$
  sober), unconditional Lemma 4.10 and Theorem 4.11 ($\Sigma\Gamma P_2$ sober), and the main
  co-frame counterexample theorem.
-/

public section

namespace Papers.arxiv_2609_39246

end Papers.arxiv_2609_39246
