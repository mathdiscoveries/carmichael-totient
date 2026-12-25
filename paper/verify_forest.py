"""Verify the complete, pinned K=60 forest plus the negative regression."""

# Standard Library
from collections import Counter
import gzip
import hashlib
import importlib.util
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
DATA = HERE / 'data'
FOREST = DATA / 'descent-60.jsonl.gz'
CHECKER = DATA / 'descent_check.py'
FOREST_SHA = '601217241cf4901312c8f1d225522a86695439379b9099fa6b4d00a43bc64af0'
CHECKER_SHA = '4c7ae7f08fcc2c703e3db180b6c0a4b670a6e856676dacae4b4a0bc547530867'


def check_digest(path, expected):
    if hashlib.sha256(path.read_bytes()).hexdigest() != expected:
        raise ValueError(f'wrong SHA-256 for {path.name}')


def required_roots(exponent):
    roots = set()
    limit = 10**exponent
    a = 2
    while 2**(a + 1) * 5 < limit:
        b = 2
        while 2**(a + 1) * 5**(b - 1) < limit:
            roots.add((a, b))
            b += 1
        a += 1
    return roots


def check_structure(record):
    """Each sequential chain starts at the unique initial valuation state."""
    nodes = record['nodes']
    if not nodes:
        raise ValueError('empty tree has no initial valuation state')
    root = nodes[0]
    if (type(root['id']) is not int or root['id'] != 0 or
            root['parent'] is not None or root['add'] is not None):
        raise ValueError('initial valuation state must have id 0 and no addition')
    for node_id, node in enumerate(nodes[1:], start=1):
        parent = node['parent']
        if (type(parent) is not int or not 0 <= parent < node_id or
                type(node['id']) is not int or node['id'] != node_id or
                node['add'] is None):
            raise ValueError('node has no linked earlier parent')


def check_file(records, theorem_check, exponent):
    """Check root coverage and the arithmetic and closing rule at every node."""
    remaining = required_roots(exponent)
    by_root = {}
    light_power = 0
    for record in records:
        key = (record['a'], record['b'])
        if key not in remaining or record['K'] != exponent:
            raise ValueError(f'unexpected or duplicate root {key}')
        remaining.remove(key)
        check_structure(record)
        errors = []
        theorem_check(record, exponent, errors.append)
        if errors:
            raise ValueError(errors[0])
        nodes = record['nodes']
        fates = Counter(n['fate'][0] for n in nodes)
        if any(n['fate'][0] == 'c' and len(n['fate'][-1]) < 2 for n in nodes):
            raise ValueError(f'{key} has a reported disjunction of size below 2')
        by_root[key] = (len(nodes), sum(len(n['forced']) for n in nodes),
                        fates['c'], fates['closed'])
        light_power += int(fates['c'] == 0 and fates['power'] > 0)
    if remaining:
        raise ValueError(f'{len(remaining)} missing initial valuation pairs')
    return by_root, light_power


def reject_mutations(check_tree, first):
    def must_reject(records, reason):
        try:
            check_file(records, check_tree, 60)
        except ValueError as exc:
            if reason not in str(exc):
                raise
        else:
            raise AssertionError(f'accepted corrupt forest: {reason}')

    # All admissible (a,b) pairs are present in this forgery but none has a node.
    forgery = ({'a': a, 'b': b, 'K': 60, 'nodes': []}
               for a, b in required_roots(60))
    must_reject(forgery, 'empty tree')
    must_reject([], 'missing initial valuation pairs')
    must_reject([first, first], 'duplicate root')
    nodes = first['nodes']
    must_reject([dict(first, nodes=[dict(nodes[0], add=[2])])],
                'initial valuation state')
    disconnected = [nodes[0], dict(nodes[1], parent=1)] + nodes[2:]
    must_reject([dict(first, nodes=disconnected)], 'no linked earlier parent')


def verify():
    check_digest(FOREST, FOREST_SHA)
    check_digest(CHECKER, CHECKER_SHA)
    spec = importlib.util.spec_from_file_location('original_checker', CHECKER)
    original = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(original)
    with gzip.open(FOREST, 'rt') as infile:
        first = json.loads(next(infile))
    reject_mutations(original.check_tree, first)
    with gzip.open(FOREST, 'rt') as infile:
        result, light_power = check_file(map(json.loads, infile),
                                         original.check_tree, 60)
    # The figure's counts and every archived per-root summary refer to these nodes.
    path = HERE / 'data/summary_data.json.gz'
    with gzip.open(path, 'rt') as infile:
        rows = json.load(infile)['k60_roots']
    if result != {(r[0], r[1]): tuple(r[2:6]) for r in rows}:
        raise ValueError('per-root statistics differ from the archived figure data')
    if light_power != 1366:
        raise ValueError('unexpected count of light roots with valuation branching')
    return result, light_power


if __name__ == '__main__':
    replay, branching = verify()
    print(f'Forest SHA-256 {FOREST_SHA}')
    print(f'Original checker SHA-256 {CHECKER_SHA}')
    print('Rejected the empty-tree forgery with all admissible root labels, '
          'missing and duplicate records, a false initial state and a detached node.')
    print(f'{len(replay):,} required valuation pairs with one linked initial state each.')
    print('Nodes, prime entries, product splits, closed leaves:',
          tuple(map(sum, zip(*replay.values()))))
    print(f'{branching:,} roots use valuation branching without a product split.')
    print('All original arithmetic and leaf-closure checks passed.')
