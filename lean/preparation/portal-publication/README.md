# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    The sharp negative eccentricity gap for C-graphs (Manna–Mandal–Tura, Open Problem 14.3)

## Original statement

    Determine the sharp negative eigenvalue-free interval between $-1-\sqrt{2}$ and $-2$ for finite connected $\mathcal C$-graphs, using the survey's maximum-rule eccentricity matrix $E_{\max}$.
    
    Write $L=-1-\sqrt{2}$. The target specifies the answer $(L,-2)$. Show that this interval is eigenvalue-free for every finite connected $\mathcal C$-graph. For every $\epsilon>0$, find a finite connected $\mathcal C$-graph with a real $E_{\max}$-eigenvalue $\lambda$ satisfying $L-\epsilon<\lambda\le L$. Also find a finite connected $\mathcal C$-graph with $E_{\max}$-eigenvalue $-2$. These witnesses rule out extending the open interval at either endpoint.

## Source or original work

    Pallabi Manna, Santanu Mandal and Fernando C. Tura, The Spectral Theory of Cographs: A Survey, Organized by Graph Matrix, arXiv:2611.06981v1 (2026). Open Problem 14.3 (Eccentricity), printed p. 22, the negative interval clause for C-graphs. Definition 2.3 gives the class, §2 gives the maximum rule and §7 gives the reduction in Theorem 7.1 and the comparison with reference [12].

## Definitions and assumptions

    Let $m\ge 1$ and let $\alpha_1,\ldots,\alpha_m$ be positive integers. The graph $C(\alpha_1)$ is the edgeless graph on $\alpha_1$ vertices. For $2\le i\le m$, set
    $$
    C(\alpha_1,\ldots,\alpha_i)=\overline{C(\alpha_1,\ldots,\alpha_{i-1})\sqcup K_{\alpha_i}}.
    $$
    Here $\sqcup$ is disjoint union, the bar is graph complement and $K_{\alpha_i}$ is the complete graph. Use all connected graphs $G=C(\alpha_1,\ldots,\alpha_m)$ with either parity of $m$. The connected one-block case is $C(1)$.
    
    For a connected graph $G$ with vertex set $V$, let $d_G(u,w)$ be graph distance and let $e_G(u)=\max_{w\in V}d_G(u,w)$. The survey's matrix is
    $$
    (E_{\max}(G))_{uw}=
    \begin{cases}
    d_G(u,w), & d_G(u,w)=\max\{e_G(u),e_G(w)\},\\
    0, & \text{otherwise}.
    \end{cases}
    $$
    A real eigenvalue $\lambda$ is witnessed by a nonzero $v\in\mathbb R^V$ with $E_{\max}(G)v=\lambda v$. The standard matrix $E_{\min}$ uses $\min\{e_G(u),e_G(w)\}$ in the entry test. The exclusion of $(-1-\sqrt{2},-2)\cup(-2,0)$ in Ashokan–Chithra, Corollary 4.3, uses $E_{\min}$ on graphs with $m=2k$, $k\ge2$ and $\alpha_{2k}\ge2$.
