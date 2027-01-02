/*
 * Copyright 2025 QiguaiAAAA
 * Licensed under the Apache License, Version 2.0 (the "License");
 * you may not use this file except in compliance with the License.
 * You may obtain a copy of the License at
 *
 * http://www.apache.org/licenses/LICENSE-2.0
 *
 * Unless required by applicable law or agreed to in writing, software
 * distributed under the License is distributed on an "AS IS" BASIS,
 * WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 * See the License for the specific language governing permissions and
 * limitations under the License.
 *
 * 版权所有 2025 QiguaiAAAA
 * 根据Apache许可证第2.0版（“本许可证”）许可；
 * 除非符合本许可证的规定，否则你不得使用此文件。
 * 你可以在此获取本许可证的副本：
 *
 * http://www.apache.org/licenses/LICENSE-2.0
 *
 * 除非所适用法律要求或经书面同意，在本许可证下分发的软件是“按原样”分发的，
 * 没有任何形式的担保或条件，不论明示或默示。
 * 请查阅本许可证了解有关本许可证下许可和限制的具体要求。
 * 中文译文来自开放原子开源基金会，非官方译文，如有疑议请以英文原文为准
 */

package moe.qingu.nickel.command.node.literal;

import it.unimi.dsi.fastutil.objects.*;
import moe.qingu.nickel.command.claim.ClaimResult;
import moe.qingu.nickel.command.context.CommandContext;
import moe.qingu.nickel.command.exception.NickelException;
import moe.qingu.nickel.command.exception.NickelPermissionException;
import moe.qingu.nickel.command.node.*;
import moe.qingu.nickel.command.utils.OptionalMode;
import moe.qingu.nickel.neume.Neume;
import moe.qingu.nickel.neume.Neumes;
import moe.qingu.nickel.reader.InputReader;
import moe.qingu.nickel.command.suggestor.Suggestion;
import moe.qingu.nickel.text.Texts;
import moe.qingu.nickel.text.builder.TextBuilder;
import moe.qingu.nickel.command.context.ExecuteContext;
import moe.qingu.nickel.command.context.SuggestContext;
import moe.qingu.nickel.command.exception.syntax.NickelSyntaxException;
import moe.qingu.nickel.command.builder.literal.LiteralsNodeBuilder;
import moe.qingu.nickel.command.node.functional.PermitNode;
import moe.qingu.nickel.command.branch.CommandBranch;
import moe.qingu.nickel.command.branch.SplitCommandBranch;

import javax.annotation.Nonnull;
import javax.annotation.Nullable;
import java.util.*;
import java.util.function.Predicate;
import java.util.stream.Collectors;
import java.util.stream.Stream;

/**
 * 多字面量节点，可以通过不同的字面量做到不同的分支。<br/>
 * 当提供的参数（args的首个 String）满足以下条件时，匹配会成功：<br/>
 * - 提供的参数是该节点的字面量之一<br/>
 * 当为可选的时候，应当设置默认的子节点
 * @see LiteralNode
 * @see LiteralsNodeBuilder
 * @author QGMoe
 */
public final class LiteralsNode<S,B> extends PermitNode<S,B> implements IOptionalNode<S,B> {
    private final Object2ReferenceMap<String,ICommandNode<? super S,? super B>> literal2Node = new Object2ReferenceOpenHashMap<>();
    private final Reference2ReferenceMap<ICommandNode<? super S,? super B>, CommandBranch> node2Branch = new Reference2ReferenceLinkedOpenHashMap<>();
    private final Reference2ReferenceMap<ICommandNode<? super S,? super B>, Predicate<? super CommandContext<? extends S>>> node2Predicate = new Reference2ReferenceOpenHashMap<>();

    private SplitCommandBranch curBranch;

    public LiteralsNode(final @Nonnull Map<? extends ICommandNode<? super S,? super B>, Set<String>> node2literals,
                        final @Nonnull Map<? extends ICommandNode<? super S,? super B>, Predicate<? super CommandContext<? extends S>>> node2predicate,
                        final @Nullable ICommandNode<? super S, ? super B> childNode) {
        super(childNode);
        validateOptionalEffect();
        node2literals.forEach((n, s)-> s.forEach(l -> {
            if(literal2Node.containsKey(l)) throw new IllegalArgumentException("duplicated key "+l);
            literal2Node.put(l, n);
        }));
        node2predicate.forEach(node2Predicate::put);
    }

    @SuppressWarnings("BooleanMethodIsAlwaysInverted")
    private boolean checkPermission(@Nonnull final CommandContext<? extends S> context,
                                    @Nullable final ICommandNode<? super S, ? super B> node) {
        if(node == null) return true;
        final @Nullable Predicate<? super CommandContext<? extends S>> predicate = node2Predicate.get(node);
        if(predicate != null) return predicate.test(context);
        else return true;
    }

    @Nullable
    private ICommandNode<? super S,? super B> decideNext(final @Nonnull InputReader<? extends S> input) throws NickelSyntaxException {
        if(!input.isRemainingEmpty()){
            final int i = input.getCursor();
            @Nullable ICommandNode<? super S,? super B> n = literal2Node.get(input.readToken());
            if(n == null && childNode != null){
                input.setCursor(i);
                return childNode;
            } else return n;
        }else if(childNode == null) throw new NickelSyntaxException(curBranch,this);
        return childNode;
    }

    @Override
    public void execute(@Nonnull final InputReader<? extends S> input, @Nonnull final ExecuteContext<? extends S> context) throws NickelException {
        if(!checkPermission(context)) throw new NickelPermissionException();

        final @Nullable ICommandNode<? super S,? super B> node = decideNext(input);

        if(!checkPermission(context, node)) throw new NickelPermissionException();

        if(node != null){
            final @Nullable CommandBranch branch = node2Branch.get(node);
            if(branch == null || branch == curBranch) context.enter(node);
            else try(final @Nonnull CommandContext.ContextStack<?> ignored = context.enter(branch)){
                context.enter(node);
            }
        } else throw new NickelSyntaxException(curBranch,this);
    }

    @Nullable
    @Override
    public Suggestion suggest(@Nonnull final InputReader<? extends S> input,
                              @Nonnull final SuggestContext<? extends S,? extends B> context) throws NickelException {
        if(!checkPermission(context)) return null;

        if(!input.isRemainingEmpty()){
            final int begin = input.getCursor();
            final String token = input.readToken();
            if(!input.canRead()){
                return new Suggestion(this, Stream.concat(literal2Node.keySet().stream()
                                .filter(literal -> literal.startsWith(token)),
                                getDefaultSuggestion(context, token, begin))
                                .sorted().collect(Collectors.toList()));
            }else {
                @Nullable ICommandNode<? super S,? super B> nextNode = literal2Node.get(token);
                if(nextNode == null && childNode != null){
                    input.setCursor(begin);
                    nextNode = childNode;
                }

                if(nextNode == null || !checkPermission(context, nextNode)) return null;

                final @Nullable CommandBranch branch = node2Branch.get(nextNode);
                if(branch == null || branch == curBranch) return context.enter(nextNode);
                else try(final @Nonnull CommandContext.ContextStack<?> ignored = context.enter(branch)){
                    return context.enter(nextNode);
                }
            }
        }else return new Suggestion(this,
                Stream.concat(literal2Node.keySet().stream(), getDefaultSuggestion(context, "", input.getCursor()))
                        .collect(Collectors.toList()));
    }

    @Nonnull
    private Stream<String> getDefaultSuggestion(@Nonnull final SuggestContext<? extends S, ? extends B> context,
                                                final @Nonnull String token,
                                                final int begin) throws NickelException {
        final int i = context.input.getCursor();
        try {
            context.input.setCursor(begin);
            final @Nullable Suggestion child;
            if(childNode != null && !(childNode instanceof LeafNode)) {
                final @Nullable CommandBranch branch = node2Branch.get(childNode);
                if (branch == null || branch == curBranch) child = context.enter(childNode);
                else try (final @Nonnull CommandContext.ContextStack<?> ignored = context.enter(branch)) {
                    child = context.enter(childNode);
                }
            }else child = null;
            return child == null? Stream.empty(): child.getSuggestions().stream().filter(s -> s.startsWith(token));
        }finally {
            context.input.setCursor(i);
        }
    }

    @Nonnull
    @Override
    public ClaimResult claim(@Nonnull final InputReader<? extends S> input) {
        input.skipWhitespaces();
        if(input.canRead()){
            final int i = input.getCursor();
            final String t = input.readToken();
            if(input.canRead()){
                if(literal2Node.containsKey(t)) return ClaimResult.YES;
            }else {
                for(final String literal: literal2Node.keySet()) if(literal.startsWith(t)) return ClaimResult.MAYBE;
            }
            input.setCursor(i);
        }
        return ifChildClaims(input);
    }

    @Nonnull
    private ClaimResult ifChildClaims(@Nonnull final InputReader<? extends S> input){
        if(childNode == null) return ClaimResult.NO; //不是可选
        return this.childNode.claim(input);
    }

    @Override
    public boolean isRouter() {
        return true;
    }

    @Nonnull
    @Override
    public SplitCommandBranch branch() {
        final Reference2ObjectOpenHashMap<ICommandNode<? super S,? super B>, ObjectOpenHashSet<String>> node2literals = new Reference2ObjectOpenHashMap<>();
        literal2Node.forEach((key, node)->{
            final @Nonnull ObjectOpenHashSet<String> set = node2literals.computeIfAbsent(node, n -> new ObjectOpenHashSet<>());
            set.add(key);
        });
        node2Branch.clear();
        node2literals.forEach((n, literals) -> {
            if(node2Branch.containsKey(n)) return;
            final CommandBranch branch = n.branch();
            Neume<?> router = null;
            for(final String l : literals) {
                if(router == null) router = Neumes.literal(l);
                else router.or(Neumes.literal(l));
            }
            if(router == null) throw new RuntimeException(); //todo
            if(n == this.childNode) router = Neumes.skippable(router).get();
            branch.concat(router);
            node2Branch.put(n, branch);
        });
        if(!node2Branch.containsKey(childNode)) Optional.ofNullable(childNode)
                .map(ICommandNode::branch)
                .ifPresent(b -> node2Branch.put(childNode, b));
        if(childNode != null){
            final @Nullable CommandBranch branch = node2Branch.remove(childNode);
            if(branch != null) node2Branch.put(childNode, branch); //最后一位
        }
        this.curBranch = new SplitCommandBranch(node2Branch.values());
        return curBranch;
    }

    @Nonnull
    @Override
    public TextBuilder<?> getDocument() {
        return IDocumentaryNode.formatAsRouter(
                literal2Node.keySet().stream().map(Texts::plain).collect(Collectors.toList()),
                getOptionalMode(),
                false);
    }

    @Override
    @Nonnull
    public OptionalMode getOptionalMode() {
        if(childNode == null) return OptionalMode.REQUIRED;
        return childNode instanceof LeafNode? OptionalMode.OPTIONAL : OptionalMode.SKIPPABLE;
    }
}
