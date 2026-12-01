# Independent argument, recorded before reading competing proof bodies

Let the five vertex-class sizes be a,b,c,d,e. If the first color occupies
u,v,w,x,y vertices, a consecutive complete bipartite pair contributes
uv+(a-u)(b-v) monochromatic edges. Sum the five consecutive expressions.

The sum is affine separately in each of its five split variables. An affine
function on [0,a] is bounded below by the smaller endpoint value, including
the degenerate a=0 case. Thus a global minimum is attained by coloring each
part uniformly. Every two-coloring of an odd cycle has a monochromatic edge;
its weight is at least the minimum adjacent-part product, and all other
monochromatic costs are nonnegative. Conversely, delete a least-weight edge
and alternate the colors along the remaining path. This attains precisely
that edge weight. The same proof works for arbitrary nonnegative real part
sizes, and the attaining splits are also integral for integral sizes.

The formal target is the exact five-variable cost optimization, with both
lower bound and attainment. Its graph interpretation uses the elementary
complete-bipartite edge-count formula above. The general triangle-free-graph
Erdős 23 conjecture is not proved. No mathematical novelty or global shortest
proof is claimed. Comparison with existing Lean results remains to be done.
