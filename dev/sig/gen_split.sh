#!/bin/bash
# 逐 op 独立进程生成签名（每进程限内存/时长），再汇总为 model/signatures/<方言>.txt。用法：bash dev/sig/gen_split.sh vector [秒] [MB]
dia=$1; T=${2:-300}; M=${3:-3000}; D=/tmp/genfrag/$dia; mkdir -p $D
ops=$(PYTHONPATH=model:dev/sig python3 -c "import sys; sys.argv=['x','$dia','1']; import odsjson as J; print(' '.join(J.ops('$dia')))" 2>/dev/null)
for op in $ops; do
  [ -f $D/$op.json ] && continue
  ( ulimit -v $((M*1024)); GEN_ONLY=$op GEN_FRAG=$D/$op.json timeout $T env PYTHONPATH=model:dev/sig python3 model/gen_opsig.py $dia >/dev/null 2>&1 ) || echo "FAIL $op" >&2
done
GEN_MERGE=$D PYTHONPATH=model:dev/sig python3 model/gen_opsig.py $dia 2>/dev/null | tail -n 1
