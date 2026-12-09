# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Ferenczi–Zamboni Conjecture 1 on longest clustering Arnoux–Rauzy words

## Original statement

    For every three-letter Arnoux–Rauzy language satisfying $(Rabc)$, is the word $v(D)$ from Proposition 14 a longest clustering word of $\Lambda(D)$, or, failing that, a longest clustering word of $\Lambda(D)$ that is cyclically conjugate to a standard Arnoux–Rauzy word?
    
    Proposition 14 shows that $v(D)$ itself belongs to the latter class. The first alternative implies the second, so the Lean target states the common length comparison. For every such $D$ and every clustering factor $w\in\Lambda(D)$ with a cyclic rotation that is a standard AR word, does $|w|\le |v(D)|$ hold?

## Source or original work

    Sébastien Ferenczi and Luca Q. Zamboni, Clustering and Arnoux–Rauzy words, arXiv:2305.18986v1 (30 May 2023). Conjecture 1, p. 15.

## Definitions and assumptions

    Use the alphabet $\{a,b,c\}$. An Arnoux–Rauzy (AR) directive $D=d_0d_1\cdots$ uses each letter infinitely often. At stage $0$ the three blocks are $a,b,c$. At step $k$ the rule $d_k$ leaves its block unchanged and appends that block on the right of each of the other two blocks. The AR language $\Lambda(D)$ consists of the contiguous factors of these blocks over all stages. A standard AR word is a stage block for some AR directive, which may differ from $D$.
    
    The condition $(Rabc)$ means that $d_0=a$ and the first rule other than $a$ is $b$. Write $\lambda_2$ for the stage of the first $c$, and $\mu_a,\mu_b$ for the first stages of $a,b$ strictly after $\lambda_2$. Label $a,b$ as $x,y$ so that $\mu_x<\mu_y$. Let $\mu$ be the first stage of the maximal run of identical rules ending at $\mu_y-1$. Let $S_{\mu_y}$ and $M_{\mu_y}$ be the shortest and middle-length blocks at stage $\mu_y$. Proposition 14 gives the word
    $$
    v(D)=S_{\mu_y}^{\,\mu_y-\mu+1}M_{\mu_y},
    $$
    where the exponent denotes repeated concatenation.
    
    For an order $u_1<u_2<u_3$ on the alphabet, form the Burrows–Wheeler transform $B_{<}(w)$ by sorting all cyclic rotations of $w$ lexicographically, with multiplicity, and reading their last letters. If $n_t$ counts occurrences of $t$ in $w$, then $w$ is clustering if for some order and some nonidentity permutation $\pi$ of the alphabet,
    $$
    B_{<}(w)=(\pi(u_1))^{n_{\pi(u_1)}}(\pi(u_2))^{n_{\pi(u_2)}}(\pi(u_3))^{n_{\pi(u_3)}}.
    $$
