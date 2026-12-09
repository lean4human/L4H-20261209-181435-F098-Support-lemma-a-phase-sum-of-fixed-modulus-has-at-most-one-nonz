# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Support lemma: a phase sum of fixed modulus has at most one nonzero coefficient

## Original statement

    Let $\mathbb T=\{z\in\mathbb C:|z|=1\}$, $m\in\mathbb N$, $a\in\mathbb C^m$ and $c\in\mathbb R$. If $|\sum_{p=1}^m a_pu_p|=c$ for all independent choices $u\in\mathbb T^m$, then at most one $a_p$ is nonzero: $a_p\ne0\ne a_q\Rightarrow p=q$.

## Source or original work

    Mathesis: ding-hu-2020-hyperdisk-regular-subset-finite-cover, version 2.
    Original manuscript: https://github.com/mathesis-papers/10.5281-zenodo.23970197-ding-hu-section-v-p-8-arxiv-1909-11256v3-negative-answers-to-the-two-open/blob/baef1e7ed1050072674d44aa31d2126ffa3db41c/versions/v2/manuscript/note.tex
    Statement location: quote_1: bytes 4406..4504 sha256 f9c0a7ebcd468ac5664a7c55a4fc37666307f864ab73e815a4891a0e58d841ec
    Mathesis target: mathesis-papers/10.5281-zenodo.23970197-ding-hu-section-v-p-8-arxiv-1909-11256v3-negative-answers-to-the-two-open/direct-95df6e7faee1e39d6f2782ce
    Source SHA-256: 64ff6595134285ff09f5af2729ea7969de0e14511f96317e8b29b33264eecd2a
    Target SHA-256: ffd3e4fd0ee6ecf7fc2bacacff7fe0802c846163d222e6f977fab021a1dd9fd2
    Public package SHA-256: 28625295cbeabcf2601a10bcdecb35fc99beae3296bee4f33f239aad0b01917a

## Definitions and assumptions

    definitions: $\mathbb T=\{z\in\mathbb C:|z|=1\}$. No other notion needed.
    
    domains: Finitely many coefficients $a_1,\dots,a_m\in\mathbb C$ (in the application $a_p=(v_p)_j$ are complex coordinates); phases $u_p\in\mathbb T$ chosen independently.
    
    quantifiers: For all $m$, all $a\in\mathbb C^m$ and $c\in\mathbb R$: if for all $u\in\mathbb T^m$, $|\sum_p a_pu_p|=c$, then for all $p,q$ with $a_p\ne0\ne a_q$, $p=q$.
    
    assumptions: $|\sum_p a_pu_p|$ takes the same value for all choices of independent phases.
    
    boundaries: $m=0$ and $m=1$ are trivially included; the all-zero vector is allowed.
    
    nonvacuity: Any $a$ with a single nonzero entry satisfies the hypothesis (e.g. $a=(1,0)$, value $c=1$).
    
    prerequisites: Elementary: compare $|a_pu+B|^2$ at $u=\pm1,\pm i$.
