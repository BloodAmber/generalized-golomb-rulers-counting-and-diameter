# A finite transfer inequality for threshold words

This proves the transfer inequality used in [Part III, Section 3](../../paper/diameter/superlinear.md). It applies to both inventories, including zero multiplicities. The Lean statement is [InventoryBridge.event_bound](../Counting/Inventory/InventoryBridge.lean).

Let $T=n+1$, let $b_i$ be nonnegative integers for $1\le i\le n$, and write $M=\sum b_i$, $S_j=\sum_{i\le j}b_i$ and $G_i=M-S_{i-1}-S_{n-i}$. Assume $n\ge1$, all $G_i>0$ and $G_i>b_i$ for $i<n$. In particular $b_n=G_n>0$. Let $W$ consist of all words of this inventory with adjacent sums at least $T$. Write $P$ for the chain started with probabilities $b_i/M$ and transitions $\mathbf1_{i+j\ge T}a_j/H_i$, where $a_iH_i=b_i$, $H_i=\sum_{j\ge T-i}a_j$ and $A=H_n$.

For any subset $E$ of $W$,

$$
\frac{|E|}{|W|}\le M A^2 \prod_{i=1}^n(G_i+1)\sum_{w\in E}P(w).
$$

**Proof.** In the adjacency product the $b_i$ successive factors for type $i$ start at $G_i+1-\mathbf1_{2i\ge T}$ and decrease by one. Dividing by the multiplicity factorials gives $|W|\ge\prod_i\binom{G_i}{b_i}$.

Set $D_i=G_i-b_i$. The scaling identities give $G_i=H_i H_{n+1-i}$ and $D_i=H_i H_{n-i}$ with $H_0=0$. The first array is invariant under reflection about $(n+1)/2$. The second is invariant under reflection about $n/2$ on $1,\ldots,n-1$, and $D_n=0$. With $0^0=1$, pairing the two products separately gives

$$
\prod_i G_i^{G_i} = \prod_i H_i^{2b_i} \prod_i D_i^{D_i}.
$$

For a binomial variable with parameters $G_i,b_i/G_i$, the value $b_i$ is a mode. Its probability is at least $1/(G_i+1)$, including the deterministic cases. Multiply these inequalities and use the identity to get

$$
1\le |W|\prod_i(G_i+1)\prod_i(b_i/H_i^2)^{b_i}.
$$

For a word with endpoints $u,v$, multiplication of the transitions yields $P(w)=(H_uH_v/M)\prod_i(b_i/H_i^2)^{b_i}$. Since $AH_i\ge G_i\ge1$, each such word has mass at least $1/(|W|MA^2\prod_i(G_i+1))$. Summing proves the claim.

In Part III, the additional estimates $n=O(K)$ and $M,A^2=O(K^{p+1})$ give a loss at most $\exp(O(K\log K))$. For the application to thick inventories, [PeakTransfer](../Counting/Inventory/PeakTransfer.lean) bounds the loss by $\exp(4(p+2)n\log n)$ for sufficiently large $n$, with $n+1$ types in that module. [SuperTransfer](../Counting/Inventory/SuperTransfer.lean) absorbs it into the exceptional probability, and [LayerReduction](../Diameter/Superlinear/LayerReduction.lean) applies the estimate to failed words.
